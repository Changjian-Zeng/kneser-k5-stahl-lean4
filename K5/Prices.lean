import K5.Core.Basic

namespace K5

def H (n : ℕ) := (n-1).choose 4 - (n-6).choose 4 + 1
def F (n : ℕ) := (n-1).choose 4 - (n-4).choose 4 + (n-4).choose 2

end K5
