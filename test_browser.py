import os
import sys
import unittest
from collections import defaultdict
from types import SimpleNamespace

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import browser
import helper


def make_page(markup):
    helper.STYLES.clear()
    doc = helper.parse_html_to_terminal(f"<html><body>{markup}</body></html>")
    helper._MARKING["form"] = browser._PageMode()
    try:
        lines = str(doc).split("\n")
    finally:
        helper._MARKING["form"] = None
    page = browser.Page.__new__(browser.Page)
    page.doc = doc
    page.lines = lines
    page.by_id = {id(el): el for el in doc.walk()}
    page._scan()
    return page


class BrowserFeatureTests(unittest.TestCase):
    def test_page_max_scroll_is_available(self):
        page = browser.Page.__new__(browser.Page)
        page.lines = ["one", "two", "three"]

        self.assertEqual(page.max_scroll(2), 1)

    def test_tabindex_controls_focus_and_sets_tab_order(self):
        page = make_page(
            '<div tabindex="2">Two</div><div tabindex="0">Zero</div>'
            '<div tabindex="1">One</div><button tabindex="1">Button</button>'
            '<div tabindex="-1">Skipped</div><button>Natural</button>'
        )

        names = [el.caption() if isinstance(el, helper.button) else el.text_content()
                 for el in page.focusables]
        self.assertEqual(names, ["One", "Button", "Two", "Zero", "Natural"])

    def test_focus_status_uses_accessible_names(self):
        page = make_page(
            '<label for="email">Email address</label><input id="email">'
            '<button aria-label="Save changes">Save</button>'
        )
        page.dom = SimpleNamespace(label_control=lambda label: label._label_control())
        email = page.doc.getElementById("email")
        button = next(el for el in page.doc.walk() if isinstance(el, helper.button))
        view = browser.Browser.__new__(browser.Browser)
        view.page = page

        self.assertIn("Email address", view.describe(email))
        self.assertEqual(view.describe(button), "button: Save changes")

    def test_keyboard_focus_has_a_visible_highlight(self):
        page = make_page('<div tabindex="0">Focus me</div>')
        page.dirty = False
        page.laid_out_for = (39, 8)
        page.width = 8
        page.scroll_x = page.scroll_y = 0
        page.max_scroll = lambda rows: max(len(page.lines) - rows, 0)
        page.focus = page.focusables[0]
        page.edit = None
        view = browser.Browser.__new__(browser.Browser)
        view.page = page
        view.rows, view.cols = 10, 40
        view.find_matches, view.find_index = [], -1
        rows = [[[" ", ""] for _ in range(view.cols)] for _ in range(view.rows)]

        view.draw_page(rows)

        self.assertTrue(any(browser.FOCUS in entry[1] for entry in rows[1]))

    def test_find_matches_across_lines_and_cycles_matches(self):
        view = browser.Browser.__new__(browser.Browser)
        lines = ["A phrase split", "across rows", "Phrase split across rows again"]
        view.page = SimpleNamespace(
            lines=lines,
            scroll_y=0,
            scroll_x=0,
            max_scroll=lambda rows: max(len(lines) - rows, 0),
        )
        view.rows, view.cols = 10, 40
        view.find_query, view.find_matches, view.find_index = "", [], -1
        view.status, view.status_until, view.need_draw = "", 0, False

        view.find("split across")
        self.assertEqual(len(view.find_matches), 2)
        self.assertEqual(view.find_index, 0)
        self.assertEqual([span[0] for span in view.find_matches[0]], [0, 1])
        view.find(direction=1)
        self.assertEqual(view.find_index, 1)
        view.find(direction=1)
        self.assertEqual(view.find_index, 0)

    def test_find_current_match_is_highlighted(self):
        page = browser.Page.__new__(browser.Page)
        page.lines = ["find this text"]
        page.dirty = False
        page.laid_out_for = (39, 8)
        page.width = 14
        page.scroll_x = page.scroll_y = 0
        page.focus = page.edit = None
        page.regions = defaultdict(list)
        page.max_scroll = lambda rows: 0
        view = browser.Browser.__new__(browser.Browser)
        view.page = page
        view.rows, view.cols = 10, 40
        view.find_query, view.find_matches, view.find_index = "", [], -1
        view.status, view.status_until, view.need_draw = "", 0, False
        view.find("this")

        rows = [[[" ", ""] for _ in range(view.cols)] for _ in range(view.rows)]
        view.draw_page(rows)

        self.assertTrue(any(browser.FIND_CURRENT in entry[1] for entry in rows[1]))


if __name__ == "__main__":
    unittest.main()
