import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

private lemma of_X_x {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    bounded_height_number_field_conditions n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma one_bounded_degree_simultaneous_vanishing_lift {σ : Type} (n : ℕ) : bounded_height_number_field_conditions n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma size_satisfies_divisibility {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    bounded_height_number_field_conditions n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact one_bounded_degree_simultaneous_vanishing_lift n
  · exact of_X_x hn _

private lemma poly_eval_scalar_factorization (hF : product_power_cancellation_witt_vector_valuation_filtration_3_2) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : ring_hom_from_pq c x a = E * ring_hom_from_pq c x (choose_rep P 𝓛 g 0 a) := by
  have h_k_exists_2 : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [mul_comm]
    simpa [mk_n_pair, map_prod, map_pow] using hE
  have h := hF R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g) 0 E
    (ring_hom_from_pq c x a) (fun _ => Nat.zero_le _) h_k_exists_2
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [choose_rep, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem construction_degree_bound_property_restatement : construction_degree_bound_property := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_p_divides R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → q (ring_hom_from_pq c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, poly_eval_scalar_factorization hF P 𝓛 g c x E hE a⟩
  have zero_adjoined_range : ∀ j f i, q (E * ring_hom_from_pq c x (matrix_entry_poly P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_p_divides j f i).1, rfl⟩
  have lift_fraction_ring : ∀ j f i a, matrix_entry_poly P 𝓛 g j f i = choose_rep P 𝓛 g 0 a → q (ring_hom_from_pq c x a) :=
    fun j f i a h => ⟨_, (h_p_divides j f i).1, by rw [h]; exact poly_eval_scalar_factorization hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (of_X_x hpos _), fun k => free _ (of_X_x hpos _)⟩,
    fun a => ⟨free _ (of_X_x hpos _), free _ (size_satisfies_divisibility hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact lift_fraction_ring 0 f (.inl (.inl (.inl none))) _ rfl
  · exact zero_adjoined_range 0 f _
  · exact zero_adjoined_range 0 f _
  · exact zero_adjoined_range _ f _
  · exact lift_fraction_ring 0 f (.inr none) _ rfl
  · exact lift_fraction_ring (j.getD 0) f (.inr (some q')) _ rfl

end bounded_height_framework_2.witt_vector_valuation_filtration
