import Proofs.flat_height_symmetric_bound

namespace bounded_height_framework.Flat

def flat_complexity_bound : Prop := flat_symmetric_bound (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def flat_tower_bound : Prop :=
  flat_general_bound (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end bounded_height_framework.Flat
