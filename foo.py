import ast
import os
import sys

def get_imports_from_file(filepath):
    imports = set()
    try:
        with open(filepath, "r", encoding="utf-8") as f:
            tree = ast.parse(f.read(), filename=filepath)
    except (SyntaxError, UnicodeDecodeError):
        return imports

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imports.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module and node.level == 0:
            imports.add(node.module.split(".")[0])
    return imports

def build_requirements(folder=".", output="requirements.txt"):
    stdlib = getattr(sys, "stdlib_module_names", set())
    found = set()
    local_modules = set()
    ignore_dirs = {".git", "__pycache__", "venv", ".venv", "env", ".env", "node_modules"}

    for root, dirs, files in os.walk(folder):
        dirs[:] = [d for d in dirs if d not in ignore_dirs]
        
        # Record local subfolders (in case you import from local packages)
        local_modules.update(dirs)

        for file in files:
            if file.endswith(".py"):
                # Record local filename without .py (e.g., "helper.py" -> "helper")
                local_modules.add(os.path.splitext(file)[0])
                found.update(get_imports_from_file(os.path.join(root, file)))

    third_party = sorted(
        pkg for pkg in found 
        if pkg not in stdlib and pkg not in local_modules
    )

    with open(output, "w", encoding="utf-8") as f:
        f.write("\n".join(third_party) + ("\n" if third_party else ""))
    print(f"Wrote {len(third_party)} packages to {output}")

if __name__ == "__main__":
    target_folder = sys.argv[1] if len(sys.argv) > 1 else "."
    build_requirements(target_folder)
