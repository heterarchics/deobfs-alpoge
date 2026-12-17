module
public import Proofs.derivation_approximation_main
public import Proofs.rational_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.main_alternative
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.height_growth_bound

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem product_le_one {a b : ℚ} (ha : a ≤ 1) (corollary_Q : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb corollary_Q zero_le_one).trans_eq (one_mul 1)


theorem matrix_inv_mul_via_row_update (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem exists_nonsingular_submatrix_with_rational_combination (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < max_det_abs w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have kernel_nonzero : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [max_det_abs] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = max_det_abs w A := hg
  have det_bound_divisibility : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, det_bound_divisibility, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [matrix_inv_mul_via_row_update, map_div₀, div_le_one (w.pos det_bound_divisibility), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr det_bound_divisibility), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem determinant_bound_by_entry_bound_dichotomy_good_bound {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def good_theta_condition (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, weighted_norm_adelic_transcendence_setup w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def good_matrix_condition_dichotomy_good_bound (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, weighted_norm_adelic_transcendence_setup w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem dichotomy_theta_or_matrix (option_eval_helper : norm_axioms) (short : simultaneous_approximation_property_adelic_transcendence_setup) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (h_config_exists : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < max_det_abs (choose_witness w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, good_theta_condition R ρ D M θ) ∨ ∃ e P, good_matrix_condition_dichotomy_good_bound R ρ D M e P := by
  classical
  choose g hg hc using fun w => exists_nonsingular_submatrix_with_rational_combination (choose_witness w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases h_config_exists w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have h_descent_approx : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (h_descent_approx _).symm⟩)
  have intertwining_structured_decomposition_partition_3 : ∀ w (z : ℚ), choose_witness w z = weighted_norm_adelic_transcendence_setup w z := option_eval_helper.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), choose_witness (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [intertwining_structured_decomposition_partition_3] at hz
    simp only [weighted_norm_adelic_transcendence_setup, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, h_siegel_exists, h_theta_5, h_theta_eq⟩ | ⟨e, he0, heq, positive_definite_lattice_reduction_holds⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, h_siegel_exists, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [weighted_norm_adelic_transcendence_setup] using h_theta_eq k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := h_theta_5 q k
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
        exact_mod_cast h1
    · apply padic_norm_le_one_implies_integer
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine product_le_one (h_theta_5 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (h_theta_eq k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set matrix_def_2 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with num_matrix
    have height_invariance_under_field_embedding : ∀ h, (Int.castRingHom ℚ).mapMatrix (matrix_def_2 h) = A h := fun h => by
      ext b a
      simp [hA, num_matrix, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have h_det_factorization : ∀ h, (((matrix_def_2 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← height_invariance_under_field_embedding h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(matrix_def_2 h).adjugate b k, by rw [← height_invariance_under_field_embedding h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, h_descent_approx]
    have hΔ : ∀ w, (matrix_def_2 (g w)).det ≠ 0 := fun w h0 => by
      have e := h_det_factorization (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have v_le_bound_expr : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (matrix_def_2 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((matrix_def_2 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have h_splits : ∀ w, P = ((matrix_def_2 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((matrix_def_2 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have h_mult_jacobian : (1 : ℝ) ≤ D * M := by nlinarith
    have prod_in_weight_submodule : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have det_bound_2 : ∀ h, |((matrix_def_2 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := determinant_bound_by_entry_bound_dichotomy_good_bound (prod_in_weight_submodule h)
      rw [← h_det_factorization] at this
      simpa using this
    have h_adjugate_bound : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine determinant_bound_by_entry_bound_dichotomy_good_bound fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact prod_in_weight_submodule h i j
    have spectrum_map_composition_2 : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ h_mult_jacobian)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [intertwining_structured_decomposition_partition_3] at this
                simpa [weighted_norm_adelic_transcendence_setup] using this
              · simpa using positive_definite_lattice_reduction_holds k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact product_le_one (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((matrix_def_2 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact det_bound_2 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ spectrum_map_composition_2 (Finset.card_le_univ _)
    · apply padic_norm_le_one_implies_integer
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((matrix_def_2 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (v_le_bound_expr (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← h_det_factorization] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine product_le_one (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact product_le_one (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((matrix_def_2 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((matrix_def_2 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((matrix_def_2 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((matrix_def_2 h).det).natAbs : ℕ) : ℚ) *
          ((((matrix_def_2 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [h_splits (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact product_le_one (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((matrix_def_2 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((matrix_def_2 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (v_le_bound_expr (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← h_det_factorization, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((matrix_def_2 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (h_adjugate_bound _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using positive_definite_lattice_reduction_holds k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.main_alternative

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.main_alternative
  bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.height_growth_bound Matrix

theorem dichotomy_conjecture_preserved_under_lift : prop_lift_preservation_f := by
  intro values filtration_shift_parameters option_eval_helper limit short 𝒮 X Φ r v μ hΦ fatou_component ε hε
  classical
  obtain ⟨theta_term_vanishing_ideal_cone_geometry, -, -, -, -, valuation_of_sum_bounded_valuation_integrality_bounds_2, -, det_valuation_bound_determinant_valuation_bounds_2⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => derivation_log_map X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set C_valuation_submodule_constructions_2 : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => prodLift_x X Φ (derivation_log_map X v) i w with h_size_bound_4
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set product_linear_factors_elliptic_torsion_conjecture : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with h_clearable_product
  set algebraic_structure_data_centralizer_adjoin_approximation : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with h_eval_eq_zero
  have omega1_relation : ∀ i, 0 ≤ algebraic_structure_data_centralizer_adjoin_approximation i := fun i => by simp only [h_eval_eq_zero]; positivity
  have h_delta_bound_4 : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < product_linear_factors_elliptic_torsion_conjecture i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have h_approx_bound_12 : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have cubic_expansion_param : chain_and_tails_property 𝒮 fun i => (product_linear_factors_elliptic_torsion_conjecture i : ℝ) := by
    simp only [h_clearable_product, Nat.cast_prod]
    exact summable_finset_prod _ fun p _ => (height_bound_implies_denominator_and_value_summable (h_approx_bound_12 p)).1
  have M_component : chain_and_tails_property 𝒮 algebraic_structure_data_centralizer_adjoin_approximation := (constant_sequence_has_growth_bound 1).add (summable_finset_sum_height_growth_bound _ fun p _ => (height_bound_implies_denominator_and_value_summable (h_approx_bound_12 p)).2)
  have h_lift_extra : chain_and_tails_property 𝒮 ρ := exp_linear_sequence_has_growth_bound (-μ)
  have h_chain_tails_bound : chain_and_tails_property 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (constant_sequence_has_growth_bound _).mul (exp_linear_sequence_has_growth_bound μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < max_det_abs (choose_witness w) (C_valuation_submodule_constructions_2 i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ fatou_component fatou_component rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, good_theta_condition (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) θ) ∨
      ∃ e P, good_matrix_condition_dichotomy_good_bound (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) e P := by
    refine hvol.mono fun i hi => dichotomy_theta_or_matrix option_eval_helper short (xs i) (C_valuation_submodule_constructions_2 i) (fun w f => ?_) hi (h_delta_bound_4 i) (hD0 i)
      (fun f a => den_dvd_n_implies_nx_integer (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.valid_row_add_condition i w f
    · left
      funext a
      simp [h_size_bound_4, prodLift_x, h, hxs, hy]
    · right
      funext a
      simp [h_size_bound_4, prodLift_x, h]
  have det_ratio_eq : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      wronskian_determinant_diophantine_approximation_framework_2_2 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => det_valuation_bound_determinant_valuation_bounds_2 (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (theta_term_vanishing_ideal_cone_geometry 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (g k : X.K)) := by
      rw [wronskian_determinant_diophantine_approximation_framework_2_2, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have eval_rename_sum_inr_eq_aeval_map : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [eval_rename_sum_inr_eq_aeval_map, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, good_theta_condition (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, good_theta_condition (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, good_theta_condition (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      denominator_bound_implies_height_bound (P := product_linear_factors_elliptic_torsion_conjecture) (B := fun i => r * ρ i * algebraic_structure_data_centralizer_adjoin_approximation i)
        (cubic_expansion_param.mul ((constant_sequence_has_growth_bound 1).add (((constant_sequence_has_growth_bound r).mul h_lift_extra).mul M_component)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, h_roots_3, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (theta_term_vanishing_ideal_cone_geometry 0))).exists
      apply hi.1
      funext a
      rw [← h_roots_3 a, h0]
      simpa using hzi
    · filter_upwards [hspec, det_ratio_eq, Filter.eventually_all.2 hΘ] with i hi hj h_roots_3
      intro w
      obtain ⟨g, c, det_bound_divisibility, hcb, hsum⟩ := hi.2.1 w
      have cubic_diophantine_bound_for_helper_fn : ∀ k, X.valid_row_add_condition i w (g k) := fun k => by
        by_contra hk
        exact det_bound_divisibility (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [h_size_bound_4, prodLift_x, hk])
      have height_bound_bilinear : ∀ k a, C_valuation_submodule_constructions_2 i w (g k) a = xs i (g k) a := fun k a => by simp [h_size_bound_4, prodLift_x, cubic_diophantine_bound_for_helper_fn k, hxs, hy]
      have h_matrix_def_2 : (Matrix.of fun b a => C_valuation_submodule_constructions_2 i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact height_bound_bilinear b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, cubic_diophantine_bound_for_helper_fn k, hcb k⟩, hj g (h_matrix_def_2 ▸ det_bound_divisibility), fun a => ?_⟩
      rw [h_roots_3 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [height_bound_bilinear]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, good_matrix_condition_dichotomy_good_bound (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set e_image_finset : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, good_matrix_condition_dichotomy_good_bound (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) e P then h.choose else 0 with transcendence_linear_dependence_from_unique_derivation
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, good_matrix_condition_dichotomy_good_bound (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, good_matrix_condition_dichotomy_good_bound (C_valuation_submodule_constructions_2 i) (ρ i) (product_linear_factors_elliptic_torsion_conjecture i) (algebraic_structure_data_centralizer_adjoin_approximation i) (e_image_finset i) (Ps i) :=
      hB.mono fun i hi => by simp only [transcendence_linear_dependence_from_unique_derivation, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have q_parameter : chain_and_tails_property 𝒮 fun i => (r.factorial : ℝ) * (product_linear_factors_elliptic_torsion_conjecture i * algebraic_structure_data_centralizer_adjoin_approximation i) ^ r := (constant_sequence_has_growth_bound _).mul ((cubic_expansion_param.mul M_component).pow r)
    have h_chain_tails_bound_2 : chain_and_tails_property 𝒮 fun i => ((r.factorial : ℝ) * (product_linear_factors_elliptic_torsion_conjecture i * algebraic_structure_data_centralizer_adjoin_approximation i) ^ r) ^ Fintype.card (Fin r → Φ) := q_parameter.pow _
    have h_chain_tails_prop : chain_and_tails_property 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (product_linear_factors_elliptic_torsion_conjecture i * algebraic_structure_data_centralizer_adjoin_approximation i) ^ r) * (product_linear_factors_elliptic_torsion_conjecture i * (3 ^ r / ρ i)) :=
      ((constant_sequence_has_growth_bound _).mul q_parameter).mul (cubic_expansion_param.mul h_chain_tails_bound)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (e_image_finset i b a) ≤ C * 𝒮.J i := fun b a =>
      denominator_bound_implies_height_bound (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (product_linear_factors_elliptic_torsion_conjecture i * algebraic_structure_data_centralizer_adjoin_approximation i) ^ r) * (product_linear_factors_elliptic_torsion_conjecture i * (3 ^ r / ρ i)))
        ((h_chain_tails_bound_2.mul ((constant_sequence_has_growth_bound 1).add h_chain_tails_prop)).mono (hspec.mono fun i hi => by
          have h0 := omega1_relation i
          have h1 := h_delta_bound_4 i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (product_linear_factors_elliptic_torsion_conjecture i * algebraic_structure_data_centralizer_adjoin_approximation i) ^ r) * (product_linear_factors_elliptic_torsion_conjecture i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => e_image_finset i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with h_cast_ne_zero
    have h_eisenstein_data : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = e_image_finset i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, h_spec, hd, hz⟩ := (hspec.and (h_eisenstein_data.and ((det_valuation_bound_determinant_valuation_bounds_2 (Fin r) eL).and (theta_term_vanishing_ideal_cone_geometry 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (e_image_finset i)ᵀ := by
        ext a b
        simp [h_cast_ne_zero, h_spec]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have h_det_norm_lower_bound : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have h_linear_map_3 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.log_derivatives v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (valuation_of_sum_bounded_valuation_integrality_bounds_2 (Fin r) Finset.univ fun b => eL a b * X.log_derivatives v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.log_derivatives v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, h_eisenstein_data, h_det_norm_lower_bound, h_linear_map_3] with i hi h_spec h_cell_property h_sum_bound
      intro w f hf implies_hecke_eigenvec_and_sl2_triple_3
      rw [h_sum_bound ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, C_valuation_submodule_constructions_2 i w ⟨f, hf⟩ b * e_image_finset i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h_spec, mul_comm]
        congr 1
        simp [h_size_bound_4, prodLift_x, implies_hecke_eigenvec_and_sl2_triple_3, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right h_cell_property (Real.exp_pos _).le
      · exact le_rfl

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
