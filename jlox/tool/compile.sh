#!/bin/bash

echo "Compiling jlox"

kotlinc src/com/craftinginterpreters/lox -include-runtime -d out/artifacts/jlox_jar/jlox.jar && 
echo "Compilation complete"