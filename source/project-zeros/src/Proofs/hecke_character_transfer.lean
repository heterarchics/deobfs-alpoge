import Mathlib
import Proofs.hecke_character_lseries_2
import Proofs.artin_from_hecke
import Proofs.dedekind_functional_equation
import Proofs.hecke_functional_eq
import Proofs.hecke_artin_equivalence

namespace invariant_function_structure.weighted_family

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def convert_to_target_structure (c : invariant_function_structure.HeckeCharacter K) : spectral_character_approximation.HeckeCharacter K where
  toFun := c.toFun
  modulus := c.modulus
  real_infinite_places := c.real_infinite_places
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def convert_back_to_source_structure (c : spectral_character_approximation.HeckeCharacter K) : invariant_function_structure.HeckeCharacter K where
  toFun := c.toFun
  modulus := c.modulus
  real_infinite_places := c.real_infinite_places
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem target_structure_instance_1 : spectral_character_approximation.dedekind_functional_equation := invariant_function_structure.target_structure_instance_1

theorem target_structure_instance_2 : spectral_character_approximation.Hecke_functional_equation_and_growth :=
  fun K _ _ c => invariant_function_structure.target_structure_instance_2 K (convert_back_to_source_structure c)

theorem target_structure_instance_3 : spectral_character_approximation.Artin_from_Hecke := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := invariant_function_structure.target_structure_instance_3 K L ψ
  exact ⟨convert_to_target_structure c, h1, h2⟩

end invariant_function_structure.weighted_family
