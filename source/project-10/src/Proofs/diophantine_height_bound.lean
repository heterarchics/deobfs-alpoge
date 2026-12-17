module
public import Proofs.weighted_homogeneous_euler
public import Proofs.minimal_prime_specialization
public import Proofs.weighted_poly_approximation
public import Proofs.algebraic_adjoin_differentials
public import Proofs.log_height_sum_bound
public import Proofs.maps_to_ring_hom
public import Proofs.log_discriminant_height
public import Proofs.monomial_product_homogeneity
public import Proofs.height_bound_frames

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.pls_height_bound_system
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.height_bound_system

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, log_height_by_label S.β x (S.β (.inl s)) + ε * ∑ b, log_height_by_label S.β x b + (Real.log |(discr F : ℝ)| + C)

def height_bounded_by (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.wellformedness_conditions x v → S.has_small_degree_annihilator e x ∨ logHeight (S.tangent_determinant v) ≤ rhs S ε C x

variable {d : ℕ} (h_height_bound_16 : height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C)
include h_height_bound_16

open pair_nonvanishing_indexed_family in
theorem height_bound_main_diophantine_height_bounds_2 (S : System) (lead : S.B → S.σ) (M : S.auxiliary_structure_system_frame lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : valuation_data_diophantine_approximation_framework_2 M.P.K F), S.wellformedness_conditions x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (a w) t ≠ 0) →
          (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (b w) t ≠ 0) →
          height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h_height_bound_16 M.P
    {k : S.Frame // (∀ i, variable_split_embedding M k i ≠ 0) ∧ M.P.determinant_ratio (variable_split_embedding M k) ≠ 0} (fun k => variable_split_embedding M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (variable_split_embedding M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have maps_to_approx : ∀ l, maps_to_approximation_maps z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have shift_deriv_mem : ∀ j l, M.P.shift_deriv j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (variable_split_embedding M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (variable_split_embedding M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have homogeneous_poly_deriv_at_zero : ∀ j l, maps_to_approximation_maps z (M.P.shift_deriv j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, shift_deriv_mem j l⟩) = v (M.free j).1 := by
      refine jacobian_uniqueness S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, shift_deriv_mem j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, shift_deriv_mem j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have boolean_component_weight := maps_to_approximation_maps.finsum_x Finset.univ fun l =>
          (maps_to_approximation_maps.aeval maps_to_approx (pderiv l (S.ρ i))).mul (maps_to_approximation_maps.maps_to_self (z := z) ⟨_, shift_deriv_mem j l⟩)
        rw [← derivation_aeval_chain_rule_approximation_maps, M.zero i, map_zero] at boolean_component_weight
        rw [← boolean_component_weight.maps_to_zero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨shift_deriv_mem j l, congrFun hw l⟩
  have hU : ∀ k i, maps_to_approximation_maps z (variable_split_embedding M k i) (S.frame_ratio lead x k (M.free i)) := by
    intro k i
    simp only [variable_split_embedding, System.frame_ratio, div_eq_mul_inv]
    exact ((maps_to_approx _).mul ((maps_to_approx _).mem_inv_x (hinv _))).add (maps_to_approximation_maps.natCast _)
  have left_kernel_of_one_minus_eps : ∀ k, maps_to_approximation_maps z (M.P.determinant_ratio (variable_split_embedding M k)) (S.frame_determinant_system_frame lead x v k) := by
    intro k
    have h := maps_to_approximation_maps.det (z := z) (M := Matrix.of fun i j => M.P.shift_deriv j (variable_split_embedding M k i) / variable_split_embedding M k i)
      fun i j => approx_log_derivative_quotient (M.P.shift_deriv j) (k.2.2 (M.free i) : ℕ) (maps_to_approx _) (maps_to_approx _) (hinv _) (homogeneous_poly_deriv_at_zero j _)
        (homogeneous_poly_deriv_at_zero j _) (hUinv k i)
    refine h.maps_to_congr ?_
    rw [System.frame_determinant_system_frame, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_frame_cond : ∀ k, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) →
      (∀ i, variable_split_embedding M k i ≠ 0) ∧ M.P.determinant_ratio (variable_split_embedding M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.maps_to_zero
    · have h := left_kernel_of_one_minus_eps k
      rw [h0] at h
      exact h.maps_to_zero
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_frame_cond _ (ha w)⟩) (fun w => ⟨b w, h_frame_cond _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold height_sum_diophantine_approximation_framework_2_2
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(left_kernel_of_one_minus_eps (a w)).maps_to_val_eq]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (variable_split_embedding M (b w) i)) ≠ 1 := by
      have boolean_component_weight : ∀ i, z.val (variable_split_embedding M (b w) i) = S.frame_ratio lead x (b w) (M.free i) := fun i => (hU (b w) i).maps_to_val_eq
      simp only [boolean_component_weight]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(left_kernel_of_one_minus_eps (b w)).maps_to_val_eq]
    by_cases h : ∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem system_height_bound_diophantine_height_bounds_2 (S : System) (lead : S.B → S.σ) (hl : S.lead_is_section lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.wellformedness_conditions x v → S.is_normalized_x lead x →
        S.has_small_degree_annihilator e x ∨ logHeight (S.tangent_determinant v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := implies_approximation_proved minimal_prime_specialization_main exit S lead hl
  choose G galois_orbit_finiteness_2 hCf using fun j => height_bound_main_diophantine_height_bounds_2 h_height_bound_16 S lead (M j) hε
  obtain ⟨e, H, hH, h_j_bound_2, existence_special_eigenvector⟩ := hcov G
  obtain ⟨c, hc⟩ := height_bound_with_frames_holds S lead hl
  refine ⟨e, ∑ j, |galois_orbit_finiteness_2 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_j_bound_2, hx⟩
  right
  obtain ⟨j, z, witness_exists_3, h_eventually_eq, hzx⟩ := existence_special_eigenvector F x v hyp hn hx
  obtain ⟨a, b, ha, hb, intertwining_structured_decomposition_partition_3⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp witness_exists_3 h_eventually_eq hzx a b ha hb
  have complex_sign_to_zmod2 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have house_one_le_one_house_function_and_theta_polynomials : z.val 1 = 1 := by
    rw [complex_sign_to_zmod2 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, log_height_by_label S.β x b := by
    refine main_result_5 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, house_one_le_one_house_function_and_theta_polynomials]
    · intro i
      rcases (M j).x_inl_formula i with h | ⟨l, h⟩
      · left
        simp only [h, house_one_le_one_house_function_and_theta_polynomials]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, complex_sign_to_zmod2 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (vanishing_on_nonbranch_image S F x v hyp l hs) hxl
  have h1 : galois_orbit_finiteness_2 j ≤ ∑ i, |galois_orbit_finiteness_2 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (galois_orbit_finiteness_2 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at intertwining_structured_decomposition_partition_3
  simp only [rhs]
  linarith

open monomial_product_weighted_homogeneity in
theorem inverse_bounded (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), height_bounded_by S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (log_discriminant_nonneg_height_bound_system F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.lead_is_section lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := system_height_bound_diophantine_height_bounds_2 h_height_bound_16 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, X_s _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_c_def
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have homogeneous_poly_deriv_at_zero : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_product_monomial_product_weighted_homogeneity c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_weighted_homogeneous_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have valuation_quadratic_bounds : S.wellformedness_conditions (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_weighted_homogeneous (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => monomial_product_monomial_product_weighted_homogeneity c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, homogeneous_poly_deriv_at_zero]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero_monomial_product_weighted_homogeneity hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have log_height_bound : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_product_monomial_product_weighted_homogeneity c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [homogeneous_poly_deriv_at_zero]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => log_height_bound l, ← Finset.mul_sum, h4, mul_zero]
  have h_valuation_norm : S.is_normalized_x lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_c_def]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ valuation_quadratic_bounds h_valuation_norm with hE | hle
  ·
    obtain ⟨H, h_alg_indep_apply, hHs, h_coeff_degree_2⟩ := hE
    refine Or.inl ⟨H, h_alg_indep_apply, bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨scaled_k_pow8, scaled_k_pow8_eq⟩ := hHs.1
    have hs := aeval_weighted_homogeneous (β := S.β ∘ Sum.inl) scaled_k_pow8_eq c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_product_monomial_product_weighted_homogeneity c scaled_k_pow8 * aeval (x ∘ Sum.inl) H := hs
    rw [h_coeff_degree_2] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (nonzero_monomial_product_weighted_homogeneity hc _)
  · right
    have hP : S.tangent_determinant (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.tangent_determinant v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.tangent_determinant]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, log_height_by_label S.β (fun l => c (S.β l) * x l) b = log_height_by_label S.β x b := fun b => by
      simp only [log_height_by_label]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end bounded_height_framework.V.pls_height_bound_system
