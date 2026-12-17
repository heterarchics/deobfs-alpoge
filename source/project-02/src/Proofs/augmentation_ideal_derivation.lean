import Mathlib

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ideal_integral_closure.augmentation_ideal_structure

open MvPolynomial

section section_label

variable {L : Type} [Field L]

private def fin2_sum (e : Fin 2 →₀ ℕ) : ℕ := e 0 + e 1

private def degree_lt_ideal (L : Type) [Field L] (k : ℕ) : Ideal (MvPolynomial (Fin 2) L) where
  carrier := {p | ∀ e : Fin 2 →₀ ℕ, fin2_sum e < k → p.coeff e = 0}
  add_mem' {p q} hp hq e he := by
    have h1 := hp e he
    have h2 := hq e he
    simp [h1, h2]
  zero_mem' e _ := by simp
  smul_mem' c p hp e he := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
    have h0 := DFunLike.congr_fun hu 0
    have h1 := DFunLike.congr_fun hu 1
    simp only [Finsupp.add_apply] at h0 h1
    rw [hp u.2 (by simp only [fin2_sum] at he ⊢; omega), mul_zero]

private theorem degree_lt_ideal_mul {a b : ℕ} {p q : MvPolynomial (Fin 2) L} (hp : p ∈ degree_lt_ideal L a)
    (hq : q ∈ degree_lt_ideal L b) : p * q ∈ degree_lt_ideal L (a + b) := by
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  have h0 := DFunLike.congr_fun hu 0
  have h1 := DFunLike.congr_fun hu 1
  simp only [Finsupp.add_apply] at h0 h1
  simp only [fin2_sum] at he
  by_cases ha : fin2_sum u.1 < a
  · rw [hp _ ha, zero_mul]
  · rw [hq _ (by simp only [fin2_sum] at ha ⊢; omega), mul_zero]

private def augmentation_ideal (L : Type) [Field L] : Ideal (MvPolynomial (Fin 2) L) := Ideal.span (Set.range X)

private theorem augmentation_ideal_pow_le_degree_lt (k : ℕ) : augmentation_ideal L ^ k ≤ degree_lt_ideal L k := by
  induction k with
  | zero => intro p _ e he; exact absurd he (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun p hp q hq => degree_lt_ideal_mul (ih hp) ?_
    refine (Ideal.span_le.2 ?_) hq
    rintro _ ⟨i, rfl⟩ e he
    have he0 : e = 0 := by
      refine Finsupp.ext fun j => ?_
      simp only [fin2_sum] at he
      fin_cases j <;> simp <;> omega
    subst he0
    simp

end section_label

section FirstOrder

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem derivation_on_ker_sq (χ : A →ₐ[L] L) (f : A →ₗ[L] L) (h1 : f 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f w = 0) (z w : A) :
    f (z * w) = χ z * f w + χ w * f z := by
  have hz : z - algebraMap L A (χ z) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hw : w - algebraMap L A (χ w) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hm := h2 _ (pow_two (RingHom.ker χ) ▸ Ideal.mul_mem_mul hz hw)
  have e : (z - algebraMap L A (χ z)) * (w - algebraMap L A (χ w)) =
      z * w - χ z • w - χ w • z + (χ z * χ w) • (1 : A) := by
    simp only [Algebra.smul_def, map_mul, mul_one]; ring
  rw [e] at hm
  simp only [map_add, map_sub, map_smul, h1, smul_eq_mul, mul_zero, add_zero] at hm
  linear_combination hm

private theorem exists_linear_map_separating {W : Submodule L A} {v : A} (frame_derivative_formula : v ∉ W) :
    ∃ f : A →ₗ[L] L, f v = 1 ∧ ∀ w ∈ W, f w = 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem frame_derivative_formula inferInstance
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun w hw => ?_⟩
  have h : f w ∈ Submodule.map f W := Submodule.mem_map_of_mem hw
  rw [hW, Submodule.mem_bot] at h
  simp [h]

private theorem exists_dual_pair_ker (χ : A →ₐ[L] L) {u₁ sum_problem_instance_parameters : A} (hu₁ : u₁ ∈ RingHom.ker χ)
    (hu₂ : sum_problem_instance_parameters ∈ RingHom.ker χ) (u_one_exists : u₁ ∉ RingHom.ker χ ^ 2)
    (not_in_span : sum_problem_instance_parameters ∉ Ideal.span {u₁} ⊔ RingHom.ker χ ^ 2) :
    ∃ f₁ f₂ : A →ₗ[L] L, (f₁ 1 = 0 ∧ f₂ 1 = 0) ∧ (∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) ∧
      f₁ u₁ = 1 ∧ f₁ sum_problem_instance_parameters = 0 ∧ f₂ u₁ = 0 ∧ f₂ sum_problem_instance_parameters = 1 := by
  have hsq : ∀ w ∈ RingHom.ker χ ^ 2, χ w = 0 := fun w hw =>
    RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero hw)
  have hχ : ∀ {c d : L} {v w : A}, v ∈ RingHom.ker χ → w ∈ RingHom.ker χ ^ 2 →
      χ (c • (1 : A) + d • v + w) = c := by
    intro c d v w frame_derivative_formula hw
    simp [RingHom.mem_ker.1 frame_derivative_formula, hsq w hw]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (d : L) (v : A), d • v ∈ Ideal.span {v} := fun d v => by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)
  have h₁ : u₁ ∉ Submodule.span L {(1 : A), sum_problem_instance_parameters} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₂ hw
      rw [hyw, RingHom.mem_ker.1 hu₁] at this
      exact this.symm
    subst hc
    by_cases hd : d = 0
    · subst hd
      apply u_one_exists
      rw [← hyw]; simpa using hw
    · apply not_in_span
      have : sum_problem_instance_parameters = d⁻¹ • u₁ + (-d⁻¹) • w := by
        rw [← hyw]; simp [smul_add, smul_smul, hd]
      rw [this]
      exact Submodule.add_mem_sup (aeval_scaling_homogeneous_norm_and_integral_dependence _ _) (by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hw)
  have h₂ : sum_problem_instance_parameters ∉ Submodule.span L {(1 : A), u₁} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₁ hw
      rw [hyw, RingHom.mem_ker.1 hu₂] at this
      exact this.symm
    subst hc
    apply not_in_span
    rw [← hyw, zero_smul, zero_add]
    exact Submodule.add_mem_sup (aeval_scaling_homogeneous_norm_and_integral_dependence _ _) hw
  obtain ⟨f₁, hf₁, hW₁⟩ := exists_linear_map_separating h₁
  obtain ⟨f₂, hf₂, hW₂⟩ := exists_linear_map_separating h₂
  have mem₁ : ∀ v ∈ ({(1 : A), sum_problem_instance_parameters} : Set A), f₁ v = 0 := fun v frame_derivative_formula =>
    hW₁ v (Submodule.mem_sup_left (Submodule.subset_span frame_derivative_formula))
  have mem₂ : ∀ v ∈ ({(1 : A), u₁} : Set A), f₂ v = 0 := fun v frame_derivative_formula =>
    hW₂ v (Submodule.mem_sup_left (Submodule.subset_span frame_derivative_formula))
  refine ⟨f₁, f₂, ⟨mem₁ 1 (by simp), mem₂ 1 (by simp)⟩, fun w hw => ⟨hW₁ w
    (Submodule.mem_sup_right hw), hW₂ w (Submodule.mem_sup_right hw)⟩, hf₁, mem₁ sum_problem_instance_parameters (by simp),
    mem₂ u₁ (by simp), hf₂⟩

private def lift_to_poly (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) : A →ₗ[L] MvPolynomial (Fin 2) L :=
  Algebra.linearMap L (MvPolynomial (Fin 2) L) ∘ₗ χ.toLinearMap + f₁.smulRight (X 0) + f₂.smulRight (X 1)

private theorem lift_to_poly_eval (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (z : A) :
    lift_to_poly χ f₁ f₂ z = C (χ z) + (f₁ z • X 0 + f₂ z • X 1) := by
  simp [lift_to_poly, MvPolynomial.algebraMap_eq, add_assoc]

private def ideal_all_coeffs (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) :
    A →ₐ[L] MvPolynomial (Fin 2) L ⧸ augmentation_ideal L ^ 2 :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ L (augmentation_ideal L ^ 2)).toLinearMap ∘ₗ lift_to_poly χ f₁ f₂)
    (by simp [lift_to_poly_eval, h1.1, h1.2])
    (by
      intro z w
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
      rw [Ideal.Quotient.eq]
      have hD : ∀ v : A, f₁ v • X 0 + f₂ v • X 1 ∈ augmentation_ideal L := fun v =>
        Ideal.add_mem _ (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩))
      have key : lift_to_poly χ f₁ f₂ (z * w) - lift_to_poly χ f₁ f₂ z * lift_to_poly χ f₁ f₂ w =
          -((f₁ z • X 0 + f₂ z • X 1) * (f₁ w • X 0 + f₂ w • X 1)) := by
        simp only [lift_to_poly_eval, derivation_on_ker_sq χ f₁ h1.1 (fun v frame_derivative_formula => (h2 v frame_derivative_formula).1),
          derivation_on_ker_sq χ f₂ h1.2 (fun v frame_derivative_formula => (h2 v frame_derivative_formula).2), smul_eq_C_mul, map_add, map_mul]
        ring
      rw [key]
      exact (Ideal.neg_mem_iff _).2 (pow_two (augmentation_ideal L) ▸ Ideal.mul_mem_mul (hD z) (hD w)))

private theorem alg_hom_to_quotient_eval (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) (z : A) :
    ideal_all_coeffs χ f₁ f₂ h1 h2 z = Ideal.Quotient.mk _ (C (χ z) + (f₁ z • X 0 + f₂ z • X 1)) := by
  simp [ideal_all_coeffs, lift_to_poly_eval]

end FirstOrder

section Lift

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem surjective_via_nilpotent_lift {B : Type} [CommRing B] [Algebra L B] (ψ : A →ₐ[L] B)
    (n : Ideal B) (N : ℕ) (hN : n ^ N = ⊥) (hbase : ∀ e : B, ∃ z, e - ψ z ∈ n ^ 2) :
    Function.Surjective ψ := by
  have product_manifold_block_decomposition : ∀ e ∈ n, ∃ z, ψ z ∈ n ∧ e - ψ z ∈ n ^ 2 := by
    intro e he
    obtain ⟨z, hz⟩ := hbase e
    refine ⟨z, ?_, hz⟩
    have := sub_mem he (Ideal.pow_le_self two_ne_zero hz)
    rwa [sub_sub_cancel] at this
  have Q : ∀ k, 1 ≤ k → ∀ e ∈ n ^ k, ∃ z, ψ z ∈ n ^ k ∧ e - ψ z ∈ n ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro e he; rw [pow_one] at he ⊢; exact product_manifold_block_decomposition e he
    | succ k hk ih =>
      intro e he
      rw [pow_succ'] at he
      refine Submodule.mul_induction_on he ?_ ?_
      · intro i hi j hj
        obtain ⟨gamma_in_level3_implies, hzi, h_mem_span⟩ := product_manifold_block_decomposition i hi
        obtain ⟨z_mul_J_mem_adjoin, h_val_cj_eq_cprime, ih_result⟩ := ih j hj
        refine ⟨gamma_in_level3_implies * z_mul_J_mem_adjoin, ?_, ?_⟩
        · rw [map_mul, pow_succ']; exact Ideal.mul_mem_mul hzi h_val_cj_eq_cprime
        · have e1 : i * j - ψ (gamma_in_level3_implies * z_mul_J_mem_adjoin) = ψ gamma_in_level3_implies * (j - ψ z_mul_J_mem_adjoin) + (i - ψ gamma_in_level3_implies) * j := by rw [map_mul]; ring
          rw [e1]
          refine add_mem ?_ ?_
          · have := Ideal.mul_mem_mul hzi ih_result
            rwa [← pow_succ'] at this
          · have := Ideal.mul_mem_mul h_mem_span hj
            rwa [← pow_add, show 2 + k = k + 1 + 1 by omega] at this
      · rintro a b ⟨complex_norm_bound, ha, ha'⟩ ⟨map_to_V, hb, hb'⟩
        refine ⟨complex_norm_bound + map_to_V, by rw [map_add]; exact add_mem ha hb, ?_⟩
        rw [map_add, show a + b - (ψ complex_norm_bound + ψ map_to_V) = a - ψ complex_norm_bound + (b - ψ map_to_V) by ring]
        exact add_mem ha' hb'
  have chain : ∀ k, ∀ e : B, ∃ z, e - ψ z ∈ n ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro e; obtain ⟨z, hz⟩ := hbase e; exact ⟨z, Ideal.pow_le_pow_right (by omega) hz⟩
    | succ k ih =>
      intro e
      obtain ⟨z, hz⟩ := ih e
      obtain ⟨z', -, hz'⟩ := Q (k + 1) (by omega) _ hz
      refine ⟨z + z', ?_⟩
      rwa [map_add, ← sub_sub]
  intro e
  obtain ⟨z, hz⟩ := chain N e
  have : e - ψ z ∈ n ^ N := Ideal.pow_le_pow_right (by omega) hz
  rw [hN, Ideal.mem_bot, sub_eq_zero] at this
  exact ⟨z, this.symm⟩

private theorem finrank_lower_bound_poly_quotient (K : ℕ)
    [Module.Finite L (MvPolynomial (Fin 2) L ⧸ augmentation_ideal L ^ (2 * K))] :
    K * K ≤ Module.finrank L (MvPolynomial (Fin 2) L ⧸ augmentation_ideal L ^ (2 * K)) := by
  let e : Fin K × Fin K → (Fin 2 →₀ ℕ) := fun nat_log_eval =>
    Finsupp.single 0 (nat_log_eval.1 : ℕ) + Finsupp.single 1 (nat_log_eval.2 : ℕ)
  have he0 : ∀ nat_log_eval, e nat_log_eval 0 = nat_log_eval.1 := by intro nat_log_eval; simp [e]
  have he1 : ∀ nat_log_eval, e nat_log_eval 1 = nat_log_eval.2 := by intro nat_log_eval; simp [e]
  have hinj : ∀ nat_log_eval y_inj, e nat_log_eval = e y_inj ↔ nat_log_eval = y_inj := by
    refine fun nat_log_eval y_inj => ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [he0, he0] at h0
    rw [he1, he1] at h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let Λ₀ : MvPolynomial (Fin 2) L →ₗ[L] (Fin K × Fin K → L) :=
    LinearMap.pi fun nat_log_eval => MvPolynomial.lcoeff L (e nat_log_eval)
  have le_max_left_2 : (augmentation_ideal L ^ (2 * K)).restrictScalars L ≤ LinearMap.ker Λ₀ := by
    intro p hp
    rw [Submodule.restrictScalars_mem] at hp
    have hp' := augmentation_ideal_pow_le_degree_lt (2 * K) hp
    rw [LinearMap.mem_ker]
    funext nat_log_eval
    have := hp' (e nat_log_eval) (by
      simp only [fin2_sum, he0, he1]
      omega)
    simpa [Λ₀] using this
  let Λ : (MvPolynomial (Fin 2) L ⧸ augmentation_ideal L ^ (2 * K)) →ₗ[L] (Fin K × Fin K → L) :=
    ((augmentation_ideal L ^ (2 * K)).restrictScalars L).liftQ Λ₀ le_max_left_2 ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv L (augmentation_ideal L ^ (2 * K))).symm.toLinearMap
  have hsurj : Function.Surjective Λ := by
    intro v
    refine ⟨Submodule.Quotient.mk (∑ nat_log_eval, v nat_log_eval • monomial (e nat_log_eval) (1 : L)), ?_⟩
    funext y_inj
    simp only [Λ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    simp [Λ₀, MvPolynomial.coeff_monomial, hinj]
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at this

end Lift

section Main

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem finrank_lower_bound_algebra_quotient [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L) (x : A)
    (hx : x ∈ RingHom.ker χ) {u₁ sum_problem_instance_parameters : A} (hu₁ : u₁ ∈ RingHom.ker χ) (hu₂ : sum_problem_instance_parameters ∈ RingHom.ker χ)
    (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0) (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0)
    (hd_one_one : f₁ u₁ = 1) (h12 : f₁ sum_problem_instance_parameters = 0) (h21 : f₂ u₁ = 0) (blocks_eq : f₂ sum_problem_instance_parameters = 1) (K : ℕ) (hK : 0 < K)
    [Module.Finite L (A ⧸ Ideal.span {x ^ (2 * K)})] :
    K * K ≤ Module.finrank L (A ⧸ Ideal.span {x ^ (2 * K)}) := by
  set N := 2 * K with card_def_2
  set n := augmentation_ideal L
  let φ := ideal_all_coeffs χ f₁ f₂ h1 h2
  have hle : n ^ N ≤ n ^ 2 := Ideal.pow_le_pow_right (by omega)
  let g := Ideal.Quotient.factorₐ L hle
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.factorₐ_apply_mk L hle p⟩
  set exponential_growth_bounds_4 := n.map (Ideal.Quotient.mk (n ^ N))
  have hnB : exponential_growth_bounds_4 ^ N = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have existence_of_differentiable_determinant_function : ∀ b, g b = 0 → b ∈ exponential_growth_bounds_4 ^ 2 := by
    intro b hb
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem] at hb
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hb
  have hnil : IsNilpotent (RingHom.ker g) := by
    refine ⟨N, ?_⟩
    rw [Submodule.zero_eq_bot, ← le_bot_iff, ← hnB]
    exact Ideal.pow_right_mono (fun b hb => Ideal.pow_le_self two_ne_zero (existence_of_differentiable_determinant_function b hb)) N
  let ψ := Algebra.FormallySmooth.liftOfSurjective φ g hg hnil
  have hψ : ∀ z, g (ψ z) = φ z := Algebra.FormallySmooth.liftOfSurjective_apply φ g hg hnil
  have h_phi_coeff_eq : ∀ i : Fin 2, ∃ z, φ z = Ideal.Quotient.mk _ (X i) := by
    intro i
    fin_cases i
    · refine ⟨u₁, ?_⟩
      simp [φ, alg_hom_to_quotient_eval, RingHom.mem_ker.1 hu₁, hd_one_one, h21]
    · refine ⟨sum_problem_instance_parameters, ?_⟩
      simp [φ, alg_hom_to_quotient_eval, RingHom.mem_ker.1 hu₂, h12, blocks_eq]
  have hφ : Function.Surjective φ := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap L A c, ?_⟩
      rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    | add p q hp hq =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := hq
      exact ⟨z + w, by rw [map_add, hz, hw, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := h_phi_coeff_eq i
      exact ⟨z * w, by rw [map_mul, hz, hw, map_mul]⟩
  have hbase : ∀ e, ∃ z, e - ψ z ∈ exponential_growth_bounds_4 ^ 2 := by
    intro e
    obtain ⟨z, hz⟩ := hφ (g e)
    exact ⟨z, existence_of_differentiable_determinant_function _ (by rw [map_sub, hψ, hz, sub_self])⟩
  have hsurj : Function.Surjective ψ := surjective_via_nilpotent_lift ψ exponential_growth_bounds_4 N hnB hbase
  have psi_eq_aeval : ψ x ∈ exponential_growth_bounds_4 := by
    set d := Ideal.Quotient.mk (n ^ N) (f₁ x • X 0 + f₂ x • X 1)
    have hd : d ∈ exponential_growth_bounds_4 := Ideal.mem_map_of_mem _ (Ideal.add_mem _
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩)))
    have h0 : g (ψ x - d) = 0 := by
      rw [map_sub, hψ]
      simp [φ, d, g, alg_hom_to_quotient_eval, RingHom.mem_ker.1 hx]
      exact sub_self _
    have := add_mem (Ideal.pow_le_self two_ne_zero (existence_of_differentiable_determinant_function _ h0)) hd
    rwa [sub_add_cancel] at this
  have h_alpha_coord_eq : ψ (x ^ N) = 0 := by
    rw [map_pow, ← Ideal.mem_bot, ← hnB]
    exact Ideal.pow_mem_pow psi_eq_aeval N
  have hI : ∀ b ∈ Ideal.span {x ^ N}, ψ b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, h_alpha_coord_eq, mul_zero]
  let θ := Ideal.Quotient.liftₐ (Ideal.span {x ^ N}) ψ hI
  have hθ : Function.Surjective θ := by
    intro e
    obtain ⟨z, rfl⟩ := hsurj e
    exact ⟨Ideal.Quotient.mkₐ L (Ideal.span {x ^ N}) z,
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {x ^ N}) ψ hI) z⟩
  have : Module.Finite L (MvPolynomial (Fin 2) L ⧸ augmentation_ideal L ^ (2 * K)) :=
    Module.Finite.of_surjective θ.toLinearMap hθ
  exact (finrank_lower_bound_poly_quotient K).trans
    (LinearMap.finrank_le_finrank_of_surjective (f := θ.toLinearMap) hθ)

theorem principal_generator_of_ker [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L)
    (x : A) (hx : x ∈ RingHom.ker χ) (a : ℕ)
    (hN : ∀ N : ℕ, 0 < N → Module.Finite L (A ⧸ Ideal.span {x ^ N}) ∧
      Module.finrank L (A ⧸ Ideal.span {x ^ N}) ≤ N * a) :
    ∃ y ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  by_contra H
  simp only [not_exists, not_and] at H
  obtain ⟨u₁, hu₁, u_one_exists⟩ := SetLike.not_le_iff_exists.1 (H 0 (zero_mem _))
  rw [Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq] at u_one_exists
  obtain ⟨sum_problem_instance_parameters, hu₂, not_in_span⟩ := SetLike.not_le_iff_exists.1 (H u₁ hu₁)
  obtain ⟨f₁, f₂, h1, h2, hd_one_one, h12, h21, blocks_eq⟩ := exists_dual_pair_ker χ hu₁ hu₂ u_one_exists not_in_span
  obtain ⟨hfin, hrank⟩ := hN (2 * (2 * a + 1)) (by omega)
  have := finrank_lower_bound_algebra_quotient χ x hx hu₁ hu₂ f₁ f₂ h1 h2 hd_one_one h12 h21 blocks_eq (2 * a + 1)
    (by omega)
  nlinarith

end Main

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ideal_integral_closure.augmentation_ideal_structure
