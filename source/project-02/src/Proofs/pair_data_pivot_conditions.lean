module
public import Proofs.fiber_graph_weight_data

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def valuation_subring_structure.pivot_count_bound (g : ℕ) (hg : 2 ≤ g) : valuation_subring_structure g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure extended_structure_with_pivot (s : graph_data_with_weight_condition) (ψ φ : Type) extends covering_data_linear_recurrence_and_polynomial_bounds s φ where
  pivot : Fin (fiber_dim_formula s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  pivot_target_set : φ → Set (gowers_sphere_energy_bounds (Fin s.β.r))
  root : Fin s.β.r
  chain_from_atTop_convergence : ∀ f, tree_data_witt_verschiebung_filtration_2.admissible_growth (pivot_target_set f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ pivot_target_set f, q.2.2.1 ≠ q.2.2.2
  inr_mem_lines : ∀ f v, pair_satisfies_condition (pivot_target_set f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev extended_structure_with_pivot.pivot_to_indexed_pair {s : graph_data_with_weight_condition} {ψ φ : Type} (c : extended_structure_with_pivot s ψ φ) : fiber_index_type s.σ.g :=
  ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, c.pivot⟩

structure pair_data_linear_recurrence_and_polynomial_bounds (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  poly_ring_2 : R[X][Y]
  bivariate_poly : R[X][Y]
  n : R[X]
  term_hdrcwx : R[X]
  degree_bound_3 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace pair_data_linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S] (P : pair_data_linear_recurrence_and_polynomial_bounds R)

def pair_data_map (f : R →+* S) : pair_data_linear_recurrence_and_polynomial_bounds S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  poly_ring_2 := P.poly_ring_2.map (mapRingHom f)
  bivariate_poly := P.bivariate_poly.map (mapRingHom f)
  n := P.n.map f
  term_hdrcwx := P.term_hdrcwx.map f
  degree_bound_3 := P.degree_bound_3
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def def_pushforward_compose_group : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : graph_data_with_weight_condition} (b : coefficient_data s R) (A B : s.σ.Γ) (e : ℕ)

structure validity_conditions_ring_homomorphism_compatibility : Prop where
  fraction : b.eqn_poly A ∣ b.index_zero_index_type_constructors_3 A (s.σ.s B 1) * P.den - b.index_zero_index_type_constructors_3 A (s.σ.s B 0) * P.num
  nonzero : product_coeff_one P.degree_bound_3 P.term_hdrcwx P.n
  polar : b.eqn_poly A ∣ derivative (b.eqn_poly A) ^ s.σ.degree_param_map_ring_hom_group * P.poly_ring_2 - C P.n
  wronskian : b.eqn_poly A ∣
    ternary_op (b.eqn_poly A) P.den P.num * P.bivariate_poly - C (P.n * P.def_pushforward_compose_group ^ e)
  coeff_one_degree_le_3 : coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group P.χ
  coeff_degree_bound : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.degree_param_map_ring_hom_group - j) * s.σ.degree_param_map_ring_hom_group
  eqn : b.eqn_poly A ∣ ∑ j ∈ Finset.range (s.σ.degree_param_map_ring_hom_group + 1), C (P.χ.coeff j) *
    (b.index_zero_index_type_constructors_3 A (s.σ.s B 0) * s.σ.aux_poly b.eqn_poly (b.index_zero_index_type_constructors_3 A) B) ^ j *
      b.index_zero_index_type_constructors_3 A (s.σ.s A 0) ^ (s.σ.degree_param_map_ring_hom_group * (s.σ.degree_param_map_ring_hom_group - j))
  discriminant_of_polynomial : coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) P.def_pushforward_compose_group
  bezout_identity_polynomial : P.def_pushforward_compose_group ^ e ∣ 1 - P.a * P.n

def curry_at_pair : Set R :=
  insert b.U (bivariate_coeff_range (b.eqn_poly A) ∪ bivariate_coeff_range P.num ∪ bivariate_coeff_range P.den ∪ bivariate_coeff_range P.poly_ring_2 ∪
    bivariate_coeff_range P.bivariate_poly ∪ coeff_range P.n ∪ coeff_range P.a ∪ coeff_range (P.def_pushforward_compose_group ^ e) ∪
      ⋃ i, bivariate_coeff_range (b.index_zero_index_type_constructors_3 A (s.basis i) %ₘ b.eqn_poly A))

end pair_data_linear_recurrence_and_polynomial_bounds

structure full_data_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) (ψ φ : Type) (R : Type) [CommRing R] where
  base : coefficient_data s R
  classes : table_data s φ R
  pair : ψ → pair_data_linear_recurrence_and_polynomial_bounds R
  part : φ → Fin s.β.r → Fin s.β.r → R
  coeff_map_4 : φ → Fin s.β.r → Fin s.β.r → R

namespace full_data_linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R)

def pair_data_map (f : R →+* S) : full_data_linear_recurrence_and_polynomial_bounds s ψ φ S where
  base := t.base.pair_data_map f
  classes := t.classes.pair_data_map f
  pair c := (t.pair c).pair_data_map f
  part c i j := f (t.part c i j)
  coeff_map_4 c i j := f (t.coeff_map_4 c i j)

variable (c : extended_structure_with_pivot s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.h_coefficient_2

def complement_value (f : φ) : R := if c.ε f = 0 then t.base.h_coefficient_2 else t.base.U

structure validity_conditions_ring_homomorphism_compatibility : Prop where
  base : t.base.validity_conditions_ring_homomorphism_compatibility
  classes : t.classes.validity_conditions_ring_homomorphism_compatibility c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base
  pair : ∀ f, (t.pair f).validity_conditions_ring_homomorphism_compatibility t.base (c.first f) (c.second f) c.power
  diagonal_base_case : ∀ f, t.classes.scale f (.inl c.pivot_to_indexed_pair) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  fiber_index_bound : ∀ f (i : fiber_index_type s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.computable_inv_computable_function_closure_2 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.gen_element_of_index_schanuel_main_existence j - t.base.gen_element_of_index_schanuel_main_existence i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  coeff_map_4 : ∀ f i j, i ≠ j → t.part f i j * t.coeff_map_4 f i j = t.small c f

def curry_at_pair : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).curry_at_pair t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ∪ t.base.ratio_def '' c.pivot_target_set f ∪
      Set.range (fun nat_log_eval : Fin s.β.r × Fin s.β.r => t.part f nat_log_eval.1 nat_log_eval.2) ∪
      Set.range fun nat_log_eval : Fin s.β.r × Fin s.β.r => t.coeff_map_4 f nat_log_eval.1 nat_log_eval.2)

def summand_weight : ψ ⊕ φ → R
  | .inl _ => t.base.h_coefficient_2
  | .inr f => t.complement_value c f * t.base.computable_inv_computable_function_closure_2 ^ c.ε f

end full_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
