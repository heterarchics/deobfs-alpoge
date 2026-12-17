import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices polynomial_variable_generators

namespace valuation_product_bounds

variable {s r : ℕ} {φ : Type}

theorem prod_exponent_eq_pow [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : simplified_variable_index_type s r φ → R) (i₀ : simplified_variable_index_type s r φ) (n : ℕ) :
    ∏ i, F i ^ polynomial_variable_generators.mk_val_x i₀ n i = F i₀ ^ n := by
  simp [polynomial_variable_generators.mk_val_x, pow_ite]

theorem le_cubic_bound {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ) :
    κ.valuation_log_sup D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold monomial_kind.valuation_log_sup
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_nat_abs_le_g_sq {κ : monomial_kind (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.monomial_kind_bounded W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem multiplicity_bounded_by_g [Fintype φ] [DecidableEq φ] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {D W T θ g : ℕ}
    (hP : P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : simplified_variable_index_type s r φ) : valuation_with_D_W P D W j f i ≤ fin_to_finsupp_degree_vector g := by
  obtain ⟨-, -, -, h_witness_10, hG, -⟩ := hP
  have h1 := le_cubic_bound (P.shape f) D W
  have h2 := sum_nat_abs_le_g_sq (h_witness_10 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : simplified_variable_index_type s r φ) n, polynomial_variable_generators.mk_val_x i₀ n i ≤ n := fun i₀ n => by
    unfold polynomial_variable_generators.mk_val_x
    split_ifs <;> omega
  have hk : valuation_with_D_W P D W j f i ≤ (P.shape f).valuation_log_sup D W + P.G j := by
    have h5 := hs (bool_to_index (P.shape f).real) ((P.shape f).valuation_log_sup D W)
    have reduction_coordinate_height_dichotomy := hs tag_special_inr_inr_inl (P.G j)
    simp only [valuation_with_D_W, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold fin_to_finsupp_degree_vector
  nlinarith

theorem product_factorization_identity_valuation_product_bounds [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ valuation_with_D_W P D W j f i =
      ring_hom_from_pq c x (bool_generator (P.shape f).real) ^ (P.shape f).valuation_log_sup D W *
        ring_hom_from_pq c x (size (P.shape f).real) ^ P.G j := by
  simp only [valuation_with_D_W, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_exponent_eq_pow]
  cases (P.shape f).real
  · simp [indexed_polynomial_family, bool_to_index, size]
  · simp only [↓reduceIte, prod_exponent_eq_pow]
    simp [indexed_polynomial_family, bool_to_index, tag_special_inr_inr_inl, size]

end valuation_product_bounds

open valuation_product_bounds in
theorem module_instance_witt_vector_valuation_filtration_3_2 : valuation_product_bounds := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_set_eq_singleton
  have hden : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [mul_comm, ← hE]
    simp [mk_n_pair, map_prod, map_pow]
  have key := hFE R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g)
    (valuation_with_D_W P D W j f) E (ring_hom_from_pq c x (product_power_expression P 𝓛 D T j f))
    (fun i => multiplicity_bounded_by_g hP (by omega) j f i) hden
  rw [product_factorization_identity_valuation_product_bounds] at key
  calc z.β (some j) f * u ^ κ.valuation_log_sup D W * v ^ P.G j
      = E * (ring_hom_from_pq c x (product_power_expression P 𝓛 D T j f) * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^
          (fin_to_finsupp_degree_vector g - valuation_with_D_W P D W j f i)) * (ring_hom_from_pq c x (bool_generator (P.shape f).real) ^
          (P.shape f).valuation_log_sup D W * ring_hom_from_pq c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, build_evaluation_structure, option_elim_polynomial, choose_rep, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = ring_hom_from_pq c x (product_power_expression P 𝓛 D T j f) := key
    _ = _ := by simp [z, build_evaluation_structure, product_power_expression, map_prod, map_pow]

end bounded_height_framework_2.witt_vector_valuation_filtration
