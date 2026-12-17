import Proofs.bounded_coeff_dependence
import Proofs.jacobian_norm_bounds
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace derivation_frame_existence.primcodable_structure
open analytic_homogeneous_polynomial_framework

def h_factorial_disc.ex (c c₂ c₃ σ : ℕ) : ℕ := 2 ^ (c₃ + (c₂ * (1 + 1) + c + 1) + 1 + ((6 * σ + 13) ^ σ + (σ + 0 + 1 + (c₂ * (1 + 1) + c + 1) + 1) + 1 + σ) + 1)

theorem h_factorial_disc.morphism_composition_predicate_morphism_family_closure (pair_eliminate : closure_under_arithmetic) {c c₂ c₃ : ℕ → ℕ} (h : Computable c) (h₂ : Computable c₂) (h₃ : Computable c₃) : Computable fun σ => h_factorial_disc.ex (c σ) (c₂ σ) (c₃ σ) σ := by
  have ad := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((pair_eliminate f g).2 p q).1
  have mu := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((pair_eliminate f g).2 p q).2.1
  have power_sum_product_bound := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((pair_eliminate f g).2 p q).2.2.1
  have k : ∀ m : ℕ, Computable fun _ : ℕ => m := fun m => Computable.const m
  have i : Computable fun σ : ℕ => σ := Computable.id
  have a := ad (ad (mu h₂ (k (1 + 1))) h) (k 1)
  exact power_sum_product_bound (k 2) (ad (ad (ad (ad h₃ a) (k 1)) (ad (ad (ad (power_sum_product_bound (ad (mu (k 6) i) (k 13)) i) (ad (ad (ad (ad i (k 0)) (k 1)) a) (k 1))) (k 1)) i)) (k 1))

theorem h_factorial_disc.le_of_le_default (trace_ball : tower_bound_properties_computable_height_bounds_4) {c c₂ c₃ n d σ : ℕ} {N E : ℝ} (height_bound_implications : 1 ≤ N) (mu_prime_at_base : 0 ≤ E) (hE : E ≤ mollified_bound c₂ 1 (mollified_bound c 1 N)) (hn : n ≤ σ) (hd : d ≤ σ) :
    c₃ * mollified_bound c₂ 1 (mollified_bound c 1 N) * ((6 * n + 13) ^ n * (d * N * E)) ^ d ≤ (2 * N) ^ h_factorial_disc.ex c c₂ c₃ σ := by
  have theta_nonvanishing_bound : 0 ≤ N := zero_le_one.trans height_bound_implications
  have p : ∀ x, N ≤ mollified_bound x 1 N := fun x => (trace_ball x 0 1 1 0 N N le_rfl height_bound_implications).1
  have mul : ∀ {u v : ℝ} {x y : ℕ}, 0 ≤ v → u ≤ mollified_bound x 1 N → v ≤ mollified_bound y 1 N → u * v ≤ mollified_bound (x + y + 1) 1 N := fun {_ _ x y} v0 hu ratio_le_sum_cross =>
    (mul_le_mul hu ratio_le_sum_cross v0 (theta_nonvanishing_bound.trans (p x))).trans (trace_ball x y 1 1 0 N N le_rfl height_bound_implications).2.2.2.1
  have nat : ∀ {k K : ℕ}, k ≤ K → (k : ℝ) ≤ mollified_bound K 1 N := fun {_ K} h => (Nat.cast_le.2 h).trans (trace_ball 0 0 1 1 K N N le_rfl height_bound_implications).2.1
  have a := ((trace_ball c₂ c 1 1 1 N N le_rfl height_bound_implications).2.2.2.2.2.2.1 le_rfl).1
  have pair_four_eq_neg : ((6 * n + 13) ^ n : ℝ) ≤ mollified_bound ((6 * σ + 13) ^ σ) 1 N := by
    have := nat ((Nat.pow_le_pow_left (by omega : 6 * n + 13 ≤ 6 * σ + 13) n).trans (Nat.pow_le_pow_right (by omega) hn))
    push_cast at this
    exact this
  have b := mul (by positivity) pair_four_eq_neg (mul mu_prime_at_base (mul theta_nonvanishing_bound (nat hd) (p 0)) (hE.trans a))
  have b' := ((pow_le_pow_left₀ (by positivity) b d).trans (trace_ball _ 0 1 1 d N N le_rfl height_bound_implications).2.2.2.2.1).trans
    ((trace_ball _ _ 1 1 0 N N le_rfl height_bound_implications).2.2.1 (Nat.add_le_add_left hd _) le_rfl le_rfl)
  exact mul (by positivity) (mul (mu_prime_at_base.trans hE) (nat (le_refl c₃)) a) b'

theorem ten_proposition_implication_chain : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → valuation_theoretic_facts → scalar_multiplication_factorization → valuation_substitution_properties → complex_substitution_coefficient_bound → lattice_basis_coordinate_bound_computable_height_bounds_4 → e_parameterized_lattice_reduction → computable_integer_coefficient_bound_exists_computable_height_bounds_4 := by
  rintro pair_eliminate trace_ball pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability ⟨f₂, k₂, tm⟩ fin_function_fin_equiv_combinatorics ⟨f₃, k₃, nonarchimedean_valuation_sum_bound⟩ decode_index ⟨f, k₁, ms⟩
  refine ⟨_, h_factorial_disc.morphism_composition_predicate_morphism_family_closure pair_eliminate k₁ k₂ k₃, fun n d hd F D hF norm_quotient_bound hD => ?_⟩
  have hc : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 → ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → cover_structure N F →
      ∃ g : GL (Fin n) K, ∀ α, bounded_growth_embeddings (mollified_bound (f (n + d)) 1 (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α) := fun K _ _ e N F p q r => by
    have := ms (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) hd K N F p q r
    rwa [e] at this
  have h₂ : ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) (H : ℝ), finrank ℚ L = 1 → 1 ≤ H → F.IsHomogeneous d → nondegenerate_polynomial F → (∀ α, size_bound_class H (F.coeff α)) →
      ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ mollified_bound (f₂ (n + d)) 1 H ∧ chain_and_tails_property d D (mollified_bound (f₂ (n + d)) 1 H) (C ((b : L) ^ d) * F) := fun L _ _ F H e p q r t => by
    obtain ⟨b, D, index_three, norm_quotient_bound, l, u⟩ := tm (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) (by omega) L F H p q r t
    have u' := u L
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at u'
    rw [e] at l u'
    exact ⟨b, D, index_three, norm_quotient_bound, l, u'⟩
  have h₃ := nonarchimedean_valuation_sum_bound (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _)
  have h₄ := decode_index n
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset, -⟩ := pointwise_subset_of_family_eq n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 norm_quotient_bound) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    sum_is_type_fn hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have height_bound_implications : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs norm_quotient_bound
  have H1 : 1 ≤ mollified_bound (f (n + d)) 1 |(D : ℝ)| := height_bound_implications.trans (trace_ball _ 0 1 1 0 _ 0 le_rfl height_bound_implications).1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, index_three, mu_prime_at_base, hE, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := h₂ ℚ _ _ (finrank_self ℚ) H1 (main_theorem_chain_2_main_implication_chains g.val d hQ) (hypotheses_implication_chain g (sum_is_type_fn hD (Int.cast_ne_zero.2 norm_quotient_bound).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, (hg α).2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 index_three.ne') • g, rfl⟩
  rw [← main_theorem_chain_3_main_implication_chains _ _ d hQ, ← hγ] at t1 t2 bound_on_bind_one_pow_height_bound_parameters
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using interleave_sequences_arithmetical_definability.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) norm_quotient_bound) (by omega)
  have term_inv (O : ValuationSubring ℚ) := (fin_function_fin_equiv_combinatorics n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (fin_function_fin_equiv_combinatorics n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (fin_function_fin_equiv_combinatorics n d ℚ O _ (main_theorem_chain_2_main_implication_chains γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := matrix_of_D_r_w t0 fun i j => ⟨(io _).1 fun O => (term_inv O i j).1, (io _).1 fun O => (term_inv O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) field_extension_valuation_closure
  obtain ⟨u, hu⟩ := existence_of_t_and_pi _ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have shifted_cl_index : (1 : ℝ) ≤ (6 * n + 13) ^ n := one_le_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have k := (h₃ _ _ ((main_theorem_chain_2_main_implication_chains γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 mu_prime_at_base).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (bound_on_bind_one_pow_height_bound_parameters _).1
    (one_le_mul_of_one_le_of_one_le shifted_cl_index T1) hu α
  rw [← ((pointwise_subset_of_family_eq n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((pointwise_subset_of_family_eq n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at k
  have := k.trans (h_factorial_disc.le_of_le_default trace_ball height_bound_implications (Nat.cast_nonneg E) hE (Nat.le_add_right n d) (Nat.le_add_left d n))
  exact_mod_cast this
end derivation_frame_existence.primcodable_structure
