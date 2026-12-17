import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

namespace denominator_inverse

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem denominator_inverse_identity (hF : product_power_cancellation_witt_vector_valuation_filtration_3_2) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R)
    (hden : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * ring_hom_from_pq c x (choose_rep P 𝓛 g 0 a) = ring_hom_from_pq c x a := by
  have hE : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [mk_n_pair, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g) 0 E
    (ring_hom_from_pq c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [choose_rep, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end denominator_inverse

open denominator_inverse in
theorem denominator_inverse_corollary : denominator_inverse := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, elimination_data_witt_vector_valuation_filtration_3.indicator_map, build_evaluation_structure, matrix_entry_poly, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (denominator_inverse_identity hF P 𝓛 c x E hden _).symm

end bounded_height_framework_2.witt_vector_valuation_filtration
