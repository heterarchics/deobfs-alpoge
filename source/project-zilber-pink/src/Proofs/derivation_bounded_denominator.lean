module
public import Proofs.derivation_extension_schinzel

@[expose] public section


noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)

namespace derivations_and_bounded_denominators

theorem sum_derivation_apply {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem extend_derivation_vanishing_on_independent (pm_map_sigma_mul_G_identity : derivation_logarithmic_matrix.existence_dual_derivations) (ring_hom_ext_via_adic_hausdorff : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have alg_indep_t : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp alg_indep_t
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, b_in_k0⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 b_in_k0
  obtain ⟨δ, -, hδ⟩ := pm_map_sigma_mul_G_identity L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sum_derivation_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have house_zero_eq_zero_house_function_and_theta_polynomials : d₁ - d₂ = 0 := by
    refine ring_hom_ext_via_adic_hausdorff κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) house_zero_eq_zero_house_function_and_theta_polynomials

end derivations_and_bounded_denominators

namespace derivations_and_bounded_denominators

theorem derivation_chain_rule_gaussian_theta_transformations {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem regularity_preservation_under_derivation (eventually_near_zero_2 : derivation_evaluation_formulas) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.place_good_condition c t ϑ) (hρ : ∀ i, aeval (𝒮.submodule_finite_support_basis c t ϑ) (ρ i) = 0) :
    𝒮.pderivative_vanishing_condition ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have homogeneous_component_preserved_under_move : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (poly_eval_via_split_hom c t ϑ f) = 𝒮.sc_bound_coefficient c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [homogeneous_component_preserved_under_move] using eventually_near_zero_2 γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have hypothesis_name : ∀ l, d (𝒮.submodule_finite_support_basis c t ϑ l) = 𝒮.submodule_finite_support_basis c t ϑ l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [structure_quotient_projection_lift.submodule_finite_support_basis, structure_quotient_projection_lift.partial_derivative_log_ratio, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [derivation_chain_rule_gaussian_theta_transformations, map_zero] at h
  simpa [hypothesis_name] using h

end derivations_and_bounded_denominators

namespace derivations_and_bounded_denominators
variable {Ω : Type} [Field Ω] {s : ℕ}

def eval_poly_ring_hom {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev uniform_family_type_derivations_and_bounded_denominators : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def bounded_denominator_algebra (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : uniform_family_type_derivations_and_bounded_denominators Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    eval_poly_ring_hom t ϑ u ≠ 0 → eval_poly_ring_hom t ϑ u ^ n * e S t ϑ = eval_poly_ring_hom t ϑ p

namespace bounded_denominator_algebra
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : uniform_family_type_derivations_and_bounded_denominators Ω s}

theorem eval_poly_ring_hom (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    bounded_denominator_algebra u fun _ _ _ t ϑ => derivations_and_bounded_denominators.eval_poly_ring_hom t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : bounded_denominator_algebra u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    derivations_and_bounded_denominators.eval_poly_ring_hom t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : bounded_denominator_algebra u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem val_int_int_cast (a : ℤ) : bounded_denominator_algebra u fun S _ _ _ _ => (a : S) :=
  (bounded_denominator_algebra.eval_poly_ring_hom (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : bounded_denominator_algebra u e) (h' : bounded_denominator_algebra u e') : bounded_denominator_algebra u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem sub_2 (h : bounded_denominator_algebra u e) (h' : bounded_denominator_algebra u e') : bounded_denominator_algebra u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : bounded_denominator_algebra u e) (h' : bounded_denominator_algebra u e') : bounded_denominator_algebra u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem bounded_div_instance (h : bounded_denominator_algebra u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    bounded_denominator_algebra u fun S _ _ t ϑ => e S t ϑ / derivations_and_bounded_denominators.eval_poly_ring_hom t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have boolean_component_weight : derivations_and_bounded_denominators.eval_poly_ring_hom t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (F : Finset ι) (e : ι → uniform_family_type_derivations_and_bounded_denominators Ω s) (h : ∀ i, bounded_denominator_algebra u (e i)) :
    bounded_denominator_algebra u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using val_int_int_cast (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → uniform_family_type_derivations_and_bounded_denominators Ω s) (h : ∀ l, bounded_denominator_algebra u (x l)) :
    bounded_denominator_algebra u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using val_int_int_cast (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end bounded_denominator_algebra
end derivations_and_bounded_denominators

namespace derivations_and_bounded_denominators
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def substitution_ring_hom_derivations_and_bounded_denominators (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem eval_map_commute_derivations_and_bounded_denominators (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_poly_ring_hom t ϑ (h.map (substitution_ring_hom_derivations_and_bounded_denominators c)) = poly_eval_via_split_hom (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [eval_poly_ring_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, poly_eval_via_split_hom]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [substitution_ring_hom_derivations_and_bounded_denominators, eval_at_derivation]

def mk_n_pair (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (substitution_ring_hom_derivations_and_bounded_denominators c) * ∏ l, ((𝒮.A l).map (substitution_ring_hom_derivations_and_bounded_denominators c) * 𝒮.B.map (substitution_ring_hom_derivations_and_bounded_denominators c))

omit [Fintype γ] [DecidableEq σ] in
theorem nondegeneracy_iff (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.place_good_condition (algebraMap Ω S ∘ c) t ϑ ↔
      eval_poly_ring_hom t ϑ (𝒮.W.map (substitution_ring_hom_derivations_and_bounded_denominators c)) = 0 ∧ eval_poly_ring_hom t ϑ (mk_n_pair 𝒮 c) ≠ 0 := by
  simp [structure_quotient_projection_lift.place_good_condition, structure_quotient_projection_lift.submodule_finite_support_basis, mk_n_pair, eval_map_commute_derivations_and_bounded_denominators, Finset.prod_ne_zero_iff]

def jacobian_derivative_form (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    uniform_family_type_derivations_and_bounded_denominators Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.submodule_finite_support_basis (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.submodule_finite_support_basis (algebraMap Ω S ∘ c) t ϑ l * 𝒮.partial_derivative_log_ratio (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem discriminant_nonzero_on_dense (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ t ϑ => poly_eval_via_split_hom (algebraMap Ω S ∘ c) t ϑ h :=
  (bounded_denominator_algebra.eval_poly_ring_hom (h.map (substitution_ring_hom_derivations_and_bounded_denominators c))).congr fun _ _ _ t ϑ _ => (eval_map_commute_derivations_and_bounded_denominators c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem A_and_B_divide_discriminant (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (substitution_ring_hom_derivations_and_bounded_denominators c) ∣ mk_n_pair 𝒮 c ∧ 𝒮.B.map (substitution_ring_hom_derivations_and_bounded_denominators c) ∣ mk_n_pair 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (substitution_ring_hom_derivations_and_bounded_denominators c) * 𝒮.B.map (substitution_ring_hom_derivations_and_bounded_denominators c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem coordinate_nonzero_on_dense (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ t ϑ => 𝒮.submodule_finite_support_basis (algebraMap Ω S ∘ c) t ϑ l :=
  ((discriminant_nonzero_on_dense 𝒮 c (𝒮.A l)).bounded_div_instance _ (A_and_B_divide_discriminant 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [eval_map_commute_derivations_and_bounded_denominators]; rfl

omit [DecidableEq σ] in
theorem auxiliary_function_nonzero_on_dense (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ t ϑ =>
      𝒮.sc_bound_coefficient (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (bounded_denominator_algebra.eval_poly_ring_hom (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [eval_poly_ring_hom]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        poly_eval_via_split_hom (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    bounded_denominator_algebra.height_sum_le_bounded_arithmetic_instances_3 _ _ fun k => (hz k).mul (discriminant_nonzero_on_dense 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (substitution_ring_hom_derivations_and_bounded_denominators c)) _ : _ ∣ mk_n_pair 𝒮 c)
  refine ((hd f).sub_2 (((discriminant_nonzero_on_dense 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).bounded_div_instance _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [structure_quotient_projection_lift.sc_bound_coefficient, eval_map_commute_derivations_and_bounded_denominators]

omit [DecidableEq σ] in
theorem nonzero_on_dense (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    bounded_denominator_algebra (mk_n_pair 𝒮 c) fun S _ _ t ϑ =>
      𝒮.partial_derivative_log_ratio (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((auxiliary_function_nonzero_on_dense 𝒮 c z (𝒮.A l)).bounded_div_instance _ (A_and_B_divide_discriminant 𝒮 c l).1).sub_2
    ((auxiliary_function_nonzero_on_dense 𝒮 c z 𝒮.B).bounded_div_instance _ (A_and_B_divide_discriminant 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, eval_map_commute_derivations_and_bounded_denominators]

omit [DecidableEq σ] in
theorem jacobian_form_nonzero_on_dense (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : bounded_denominator_algebra (mk_n_pair 𝒮 c) (jacobian_derivative_form 𝒮 ρ c z i) :=
  bounded_denominator_algebra.height_sum_le_bounded_arithmetic_instances_3 _ _ fun l => (bounded_denominator_algebra.aeval _ _ (coordinate_nonzero_on_dense 𝒮 c)).mul
    ((coordinate_nonzero_on_dense 𝒮 c l).mul (nonzero_on_dense 𝒮 c z l))

end derivations_and_bounded_denominators

namespace derivations_and_bounded_denominators

theorem eval_indeterminate_equals_aeval {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    eval_poly_ring_hom (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, eval_poly_ring_hom, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem indeterminates_algebraically_independent (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end derivations_and_bounded_denominators

open derivations_and_bounded_denominators in
theorem main_implication_chain_two_result_schinzel_height_bounds : main_implication_chain_2_schinzel_height_bounds := by
  intro pm_map_sigma_mul_G_identity ring_hom_ext_via_adic_hausdorff eventually_near_zero_2 hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := jacobian_form_nonzero_on_dense 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, moller_char_formula, h_moller_2⟩ := extend_derivation_vanishing_on_independent pm_map_sigma_mul_G_identity ring_hom_ext_via_adic_hausdorff T (indeterminates_algebraically_independent Ω s) κ hfg D
  have hgen : ∀ threshold_val : L, Polynomial.aeval threshold_val (𝒮.W.map (substitution_ring_hom_derivations_and_bounded_denominators c)) = 0 →
      Polynomial.aeval threshold_val (p * mk_n_pair 𝒮 c) = 0 := by
    intro threshold_val hW
    rw [← eval_indeterminate_equals_aeval] at hW ⊢
    by_cases hu : eval_poly_ring_hom T threshold_val (mk_n_pair 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have h_level_bounds := (nondegeneracy_iff 𝒮 c T threshold_val).2 ⟨hW, hu⟩
    have htan := regularity_preservation_under_derivation eventually_near_zero_2 𝒮 ρ (algebraMap Ω L ∘ c) T threshold_val (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using moller_char_formula ⟨c k, hc k⟩)
      h_moller_2 h_level_bounds (hvalid L T threshold_val h_level_bounds).1 i
    have h := hp L T threshold_val hu
    rw [show jacobian_derivative_form 𝒮 ρ c z i L T threshold_val = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (nondegeneracy_iff 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : eval_poly_ring_hom t ϑ p = 0 := by
    have : eval_poly_ring_hom t ϑ (p * mk_n_pair 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
