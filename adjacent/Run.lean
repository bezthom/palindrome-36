import Search
open Adjacent
def main : IO Unit := do
  if !test 5 7 five then throw (IO.userError "five failed")
  IO.println "five passed"
  if !test 4 11 four then throw (IO.userError "four failed")
  IO.println "four passed"
