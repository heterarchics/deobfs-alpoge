module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  simp [hy]

private lemma valuation_zero_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuation_one_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_int (z : valuation_data_diophantine_approximation_framework_2 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma valuation_additive_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_add]
  rfl

private lemma valuation_val_mul (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_mul]
  rfl

private lemma val_aeval_on_A (z : valuation_data_diophantine_approximation_framework_2 K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, val_int z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [valuation_additive_height_bound_algebraic_independence z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [valuation_val_mul z hp.1 (he i), hp.2]⟩

private lemma ring_hom_nonzero_inv (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := valuation_val_mul z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, valuation_one_height_bound_algebraic_independence] at h1
  exact one_ne_zero h1

end Point

private lemma lam_sq_J_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) : 0 ≤ loc_scale P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma anti_mono_ideal_height_bound_algebraic_independence_2 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (left_kernel_of_one_minus_eps : vanishing_with_nonvanishing_polynomial J h c v) : vanishing_with_nonvanishing_polynomial I h c v :=
  ⟨fun f hf => left_kernel_of_one_minus_eps.1 f (hle hf), left_kernel_of_one_minus_eps.2⟩

private lemma add_generator {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : vanishing_with_nonvanishing_polynomial I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    vanishing_with_nonvanishing_polynomial (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma anti_mono_ideal_height_bound_algebraic_independence_3 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : bounded_algebraic_independence_condition I h s) : bounded_algebraic_independence_condition J h s := by
  intro L _ _ c v hon
  exact hI L c v (anti_mono_ideal_height_bound_algebraic_independence_2 hle hon)

private lemma ideal_strict_lt_span_singleton {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section ideal_height_property
variable {P : Pair} (𝒰 : pair_nonvanishing_indexed_family P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma cover_split {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      vanishing_with_nonvanishing_polynomial I h c (fun i => z.val (𝒰.gen i)) →
        vanishing_with_nonvanishing_polynomial I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ vanishing_with_nonvanishing_polynomial I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.ideal_height_property 𝒟 ε I₁ h₁) (e₂ : 𝒰.ideal_height_property 𝒟 ε I₂ h₂) : 𝒰.ideal_height_property 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, h_psi_prop_4, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, rho_two_exists, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min h_psi_prop_4 rho_two_exists, ?_⟩
  intro F _ _ hF z c hG hc hon boolean_component_weight
  have hs := lam_sq_J_nonneg P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * loc_scale P z) ∧ 𝒰.height_bound_condition_height_bound_generator_system ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨boolean_component_weight.1.trans (mul_le_mul_of_nonneg_right hle hs), boolean_component_weight.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma of_no_witness {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ vanishing_with_nonvanishing_polynomial I h c (fun i => z.val (𝒰.gen i))) : 𝒰.ideal_height_property 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma base_case_height_bound_algebraic_independence : 𝒰.ideal_degree_implication 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine of_no_witness 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr 
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma inductive_step_height_bound_algebraic_independence (hopen : degree_increment_property_height_bound_algebraic_independence 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.ideal_degree_implication 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)) :
    bounded_algebraic_independence_condition I h (s + 1) → 𝒰.ideal_height_property 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have h_ideal_height_ext : ∀ a, a ∉ I → 𝒰.ideal_height_property 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (ideal_strict_lt_span_singleton ha) (anti_mono_ideal_height_bound_algebraic_independence_3 le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine of_no_witness 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have kernel_nonzero : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨kernel_nonzero, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine cover_split 𝒰 ∅ ?_ (h_ideal_height_ext a ha) (h_ideal_height_ext b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (add_generator hon h0)
    · exact Or.inr (add_generator hon h0)
  by_cases hdom : valuation_dominance_condition_main_multivariable_approximation I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have rational_in_zmultiples_implies_zero : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine of_no_witness 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have boolean_component_weight := val_aeval_on_A z 𝒰.gen (fun i => hG _ (by simp)) f
      refine ring_hom_nonzero_inv z boolean_component_weight.1 (hG _ (by simp)) rational_in_zmultiples_implies_zero ?_
      rw [boolean_component_weight.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have rational_in_zmultiples_implies_zero : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine cover_split 𝒰 (Finset.univ.image 𝒰.gen) ?_ (h_ideal_height_ext _ hr) (h_ideal_height_ext _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (add_generator hon ?_)
      have boolean_component_weight := (val_aeval_on_A z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [rational_in_zmultiples_implies_zero, valuation_zero_height_bound_algebraic_independence] at boolean_component_weight
      rw [aeval_rename, Sum.elim_comp_inr]
      exact boolean_component_weight.symm
  obtain ⟨h', hh', h_extra_31⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine cover_split 𝒰 ∅ ?_ h_extra_31 (h_ideal_height_ext h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (add_generator hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end ideal_height_property

theorem base_case_from_inductive_step : third_chain_implication := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact base_case_height_bound_algebraic_independence 𝒰
  | succ s ih => exact fun γ _ I h => inductive_step_height_bound_algebraic_independence 𝒰 hopen hε ih h I

end bounded_height_framework.V.height_bound_algebraic_independence
