#!/bin/bash

export PATH=$(brew --prefix dart-lang/dart/dart@2.19)/bin:$PATH

cd ~/Documents/personal\ code/Isabellox/

dart tool/test.dart jlox --interpreter tool/execute.sh