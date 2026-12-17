module

public import Proofs.cone_decomposition_validity
public import Proofs.unit_matrix_transvection
public import Proofs.independent_family_props
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def matrix_transfer_sieve_cone_convolution_main_constructions {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

namespace unit_matrix_transvection_transfer

theorem matrix_transfer_on_image {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    matrix_transfer_sieve_cone_convolution_main_constructions e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [matrix_transfer_sieve_cone_convolution_main_constructions]
  rw [dif_pos h, hc]

theorem matrix_transfer_off_image {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : matrix_transfer_sieve_cone_convolution_main_constructions e g X t = X t := by
  simp only [matrix_transfer_sieve_cone_convolution_main_constructions]
  rw [dif_neg ht]

theorem matrix_transfer_mul {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : matrix_transfer_sieve_cone_convolution_main_constructions e (g * h) X = matrix_transfer_sieve_cone_convolution_main_constructions e g (matrix_transfer_sieve_cone_convolution_main_constructions e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [matrix_transfer_on_image he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [matrix_transfer_off_image e _ _ ht, matrix_transfer_off_image e _ _ ht, matrix_transfer_off_image e _ _ ht]

theorem matrix_transfer_identity {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : matrix_transfer_sieve_cone_convolution_main_constructions e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [matrix_transfer_on_image he]
    simp [Matrix.one_apply]
  · exact matrix_transfer_off_image e _ _ ht

theorem matrix_transfer_transvection {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    matrix_transfer_sieve_cone_convolution_main_constructions e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [matrix_transfer_on_image he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def matrix_transfer_equiv {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (h_log_height_bound_9 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := matrix_transfer_sieve_cone_convolution_main_constructions e g
  invFun := matrix_transfer_sieve_cone_convolution_main_constructions e h
  left_inv X := by
    show matrix_transfer_sieve_cone_convolution_main_constructions e h (matrix_transfer_sieve_cone_convolution_main_constructions e g X) = X
    rw [← matrix_transfer_mul he, h_log_height_bound_9, matrix_transfer_identity he]
  right_inv X := by
    show matrix_transfer_sieve_cone_convolution_main_constructions e g (matrix_transfer_sieve_cone_convolution_main_constructions e h X) = X
    rw [← matrix_transfer_mul he, hgh, matrix_transfer_identity he]

def decode_equiv {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem matrix_transfer_preserves_property {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (h_log_height_bound_9 : h * g = 1) {G : product_finite_type → τ → ZMod (p ^ n)} (hG : uniform_random_variable G) : uniform_random_variable fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e g (G ω) := by
  have h' : uniform_random_variable fun ω => matrix_transfer_equiv he g h hgh h_log_height_bound_9 (G ω) := hG.comp (equiv_is_valid _)
  exact h'

theorem diagonal_transfer_cone_invariant (S : zeta_measure_structure D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : product_finite_type → τ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      matrix_transfer_sieve_cone_convolution_main_constructions e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [matrix_transfer_on_image he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [matrix_transfer_off_image e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, hu]
  exact finset_sum_congr_modular_pair_constructions fun t _ =>
    additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance S (hA t) (u t) (((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 t)

theorem transvection_transfer_cone_invariant (S : zeta_measure_structure D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A t)) (submatrix_from_rows : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : product_finite_type → τ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    uniform_random_variable (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e (Matrix.transvection α γ c) (F ω)) ∧
      additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e (Matrix.transvection α γ c) (F ω)) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, uniform_random_variable (fun ω t => if t ∈ s then matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t else F ω t) ∧
      additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω t => if t ∈ s then matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t else F ω t) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s height_of_finite_family_nonneg ih =>
    obtain ⟨hU, hM⟩ := ih
    set definable_by_bounded_degree_polynomials : product_finite_type → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t else F ω t with h_coeff_bounded_3
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_transfer_transvection he, if_pos rfl]
      have hγ : ∀ ω, matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_transfer_transvection he, if_neg hαγ.symm]
      have kernel_nonzero_2 : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have one_point_weighted_sum_probabilistic_independence_bounds : (fun ω t => if t ∈ insert (e (k, α)) s then matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t else F ω t) =
          fun ω => Function.update (definable_by_bounded_degree_polynomials ω) (e (k, α)) (definable_by_bounded_degree_polynomials ω (e (k, α)) + c * definable_by_bounded_degree_polynomials ω (e (k, γ))) := by
        funext ω t
        by_cases h_norm_sq_nonneg : t = e (k, α)
        · subst h_norm_sq_nonneg
          simp [h_coeff_bounded_3, height_of_finite_family_nonneg, hα, hγ]
        · simp [h_coeff_bounded_3, Function.update_of_ne h_norm_sq_nonneg, Finset.mem_insert, h_norm_sq_nonneg]
      have hst : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [submatrix_from_rows k α γ]
        simp
      have h_approx_cond_14 := additive_combinatorics_sieve.Cone.invariant_under_update S hA kernel_nonzero_2 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at h_approx_cond_14
      have hU' : uniform_random_variable fun ω => decode_equiv kernel_nonzero_2 c (definable_by_bounded_degree_polynomials ω) := hU.comp (equiv_is_valid _)
      rw [one_point_weighted_sum_probabilistic_independence_bounds]
      exact ⟨hU', h_approx_cond_14.trans hM⟩
    · have one_point_weighted_sum_probabilistic_independence_bounds : (fun ω t => if t ∈ insert t0 s then matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t else F ω t) = definable_by_bounded_degree_polynomials := by
        funext ω t
        by_cases h_norm_sq_nonneg : t = t0
        · subst h_norm_sq_nonneg
          have hfix : matrix_transfer_sieve_cone_convolution_main_constructions e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, matrix_transfer_transvection he, if_neg hd]
            · exact matrix_transfer_off_image e _ _ hx
          simp [h_coeff_bounded_3, height_of_finite_family_nonneg, hfix]
        · simp [h_coeff_bounded_3, Finset.mem_insert, h_norm_sq_nonneg]
      rw [one_point_weighted_sum_probabilistic_independence_bounds]
      exact ⟨hU, hM⟩

end unit_matrix_transvection_transfer

theorem invertible_matrix_transfer_cone_invariant (S : zeta_measure_structure D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A t))
    (submatrix_from_rows : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : product_finite_type → τ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := unit_matrix_transvection_transfer.property_holds_for_all_unit_matrices (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : product_finite_type → τ → ZMod (p ^ n), uniform_random_variable G →
      uniform_random_variable (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e g (G ω)) ∧ additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => matrix_transfer_sieve_cone_convolution_main_constructions e g (G ω)) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A G)
    (fun d G hG => ⟨unit_matrix_transvection_transfer.matrix_transfer_preserves_property he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      unit_matrix_transvection_transfer.diagonal_transfer_cone_invariant S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := unit_matrix_transvection_transfer.transvection_transfer_cone_invariant S he hA submatrix_from_rows hαγ c h1
      simp only [unit_matrix_transvection_transfer.matrix_transfer_mul he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem product_matrix_transfer_cone_invariant (S : zeta_measure_structure D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : product_finite_type → κ × Δ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : κ × Δ => b x.1) F := by
  have h := invertible_matrix_transfer_cone_invariant S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), matrix_transfer_sieve_cone_convolution_main_constructions (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using unit_matrix_transvection_transfer.matrix_transfer_on_image (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
