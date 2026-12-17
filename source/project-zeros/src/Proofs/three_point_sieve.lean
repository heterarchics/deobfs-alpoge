module
public import Proofs.sieve_weight_constructions
public import Proofs.binomial_cone_transform

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Filter

open spectral_character_approximation.cone_evaluation_bounds

open Classical in
def three_point_set_sieve_constructions (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => option_int_type.mk_word p (Q_to_B v)

open Classical in
def three_point_index (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = option_int_type.mk_word p (Q_to_B 0) then 0 else if x = option_int_type.mk_word p (Q_to_B 1) then 1 else 2

end spectral_character_approximation.Filter
