import Mathlib
import Proofs.hecke_character_lseries
import Proofs.ideal_character_values

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def def_char_from_hom (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)] (χ : coprime_ideal_quotient_type K M m →* ℂˣ) :
    HeckeCharacter K where
  toFun := ideal_character_value χ
  modulus := m
  real_infinite_places := real_places_of_character χ
  modulus_ne_bot := hm
  map_top := ideal_char_at_top_equals_one χ
  map_mul := ideal_char_multiplicative χ
  norm_le_one := ideal_char_bounded_by_one χ
  eq_zero_iff := ideal_char_zero_iff_not_coprime χ
  map_span := principal_ideal_char_product_formula χ

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
