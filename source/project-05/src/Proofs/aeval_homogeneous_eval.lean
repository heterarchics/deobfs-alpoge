module
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.chart_compatible_derivations
open MvPolynomial

variable (S : number_field_setup) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_rep_vanishes_iff {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.pointed_stalk_hom L} {x}
    (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aeval_alg_hom_commute {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem eval_eq_aeval_chart_compatible_derivations (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem aeval_composition_bind {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem span_eq_of_map_eq {P : S.G.pointed_stalk_hom K} {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (h : S.frobenius_twisted_vector P = H) :
    S.stabilizer_subgroup_transcendence_setup P = H := by
  ext b
  rw [S.mem_iff_shift P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem eval_zero_of_aeval_zero {Z : S.G.pointed_stalk_hom K₀} {p : S.G.pointed_stalk_hom S.E} {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ) (hp : p.compatibility_condition_extension_data_boundedness x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.structure_equivalence_under_substitution S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [eval_eq_aeval_chart_compatible_derivations]
  exact (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (E := S.E) morphism_evaluation_at_points hp hζ hx).1 h F hF

theorem existence_of_additive_subgroup_pair {Z : S.G.pointed_stalk_hom K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ)
    (hζ : ζ o = 1) {p : S.G.pointed_stalk_hom S.E} {x : Fin (S.r + 1) → S.E} (hp : p.compatibility_condition_extension_data_boundedness x) (hx : x o = 1)
    (h_div_2 : Z.structure_equivalence_under_substitution S.E p) : ∃ J : AddSubgroup (S.G.pointed_stalk_hom K₀ × S.G.pointed_stalk_hom S.E),
      (∀ (Q : S.G.pointed_stalk_hom K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) ∧ q.compatibility_condition_extension_data_boundedness fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.structure_equivalence_under_substitution S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have h_psi_eq : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have existence_of_differentiable_determinant_function : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← h_psi_eq, hF]; rfl
    rw [← eval_eq_aeval_chart_compatible_derivations]
    exact eval_zero_of_aeval_zero S morphism_evaluation_at_points hp hζ hx h_div_2 h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) existence_of_differentiable_determinant_function).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) existence_of_differentiable_determinant_function
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) ∧ q.compatibility_condition_extension_data_boundedness fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (left_kernel_of_one_minus_eps Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b corollary_Q kernel_nonzero
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous hQ i
      rw [aeval_composition_bind] at h0
      have h1 := eval_zero_of_aeval_zero S morphism_evaluation_at_points hp hζ hx h_div_2 h0
      rw [eval_eq_aeval_chart_compatible_derivations, ← aeval_composition_bind] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness fun l => eval x (a l) :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous heq ⟨b, corollary_Q, kernel_nonzero⟩
    refine ⟨q, hq, (left_kernel_of_one_minus_eps Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [aeval_rep_vanishes_iff hQ hF] at h0
    rw [aeval_rep_vanishes_iff hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := eval_zero_of_aeval_zero S morphism_evaluation_at_points hp hζ hx h_div_2 h1
    rw [eval_eq_aeval_chart_compatible_derivations, aeval_bind₁] at h2
    exact h2

theorem triviality_from_base_field {q : S.G.pointed_stalk_hom S.E} (h : (0 : S.G.pointed_stalk_hom K₀).structure_equivalence_under_substitution S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.pointed_stalk_hom S.E).1.rep
  have h0 : (0 : S.G.pointed_stalk_hom K₀).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (0 : S.G.pointed_stalk_hom S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.pointed_stalk_hom S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.pointed_stalk_hom K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [aeval_rep_vanishes_iff h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.compatibility_condition_extension_data_boundedness (c • e0) := by rw [← hq]; exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation q
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hq' ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (0 : S.G.pointed_stalk_hom S.E)).smul hc)

theorem homogeneous_representative_exists {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.pointed_stalk_hom K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.compatibility_condition_extension_data_boundedness fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu boolean_component_weight
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := boolean_component_weight
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.compatibility_condition_extension_data_boundedness fun l => aeval ζ (c l) := by
    have h1 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => exists_homogeneous_component_matching_at_coordinate (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem nonvanishing_aeval_implies_nonvanishing_eval {Z : S.G.pointed_stalk_hom K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.frobenius_twisted_vector Z, ∃ x, p.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector Z) Z := (S.equivalence_iff Z Z).2 (by intro q e hq h0; exact h0)
  have h_homogeneous_mul : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have h_homogeneous_in_set : ∀ p ∈ S.frobenius_twisted_vector Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.compatibility_condition_extension_data_boundedness ((p.1.rep o)⁻¹ • p.1.rep) := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [aeval_rep_vanishes_iff hx h_homogeneous_mul, map_mul, ← eval_eq_aeval_chart_compatible_derivations S _ F, h1, mul_zero]
  have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (X o * F) _ h_homogeneous_mul h_homogeneous_in_set
  rw [aeval_rep_vanishes_iff morphism_evaluation_at_points h_homogeneous_mul, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem add_constant_preserves_compatibility {Z : S.G.pointed_stalk_hom K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ)
    (hζ : ζ o = 1) {p : S.G.pointed_stalk_hom S.E} {x : Fin (S.r + 1) → S.E} (hp : p.compatibility_condition_extension_data_boundedness x) (hx : x o = 1)
    (h_div_2 : Z.structure_equivalence_under_substitution S.E p) (c : S.G.pointed_stalk_hom S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).compatibility_condition_extension_data_boundedness (fun l => aeval ζ (w l)) ∧ (p + c).compatibility_condition_extension_data_boundedness fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.pointed_stalk_hom S.E).1.rep
  have hy : (-c : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness y := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have h_sum_elim_eq_2 : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, h_sum_elim_eq_2]
  have eval_sigma_eq : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [eval_eq_aeval_chart_compatible_derivations, homogeneous_form_eval_diophantine_approximation_main_2]) <;> rfl
  have hc' : (S.const K₀ (-c)).compatibility_condition_extension_data_boundedness fun m => algebraMap S.E K₀ (y m) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have kernel_nonzero : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← homogeneous_form_eval_diophantine_approximation_main_2] at h0
    exact hjl (by rw [← eval_sigma_eq]; exact eval_zero_of_aeval_zero S morphism_evaluation_at_points hp hζ hx h_div_2 h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).compatibility_condition_extension_data_boundedness fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ morphism_evaluation_at_points hc' j l₀ kernel_nonzero
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact homogeneous_form_eval_diophantine_approximation_main_2 ζ l
  · have h1 : (p - -c).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact eval_sigma_eq l

theorem map_homogeneous_bind_compatibility {Z Ψ : S.G.pointed_stalk_hom K₀} {ζ : Fin (S.r + 1) → K₀} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).compatibility_condition_extension_data_boundedness fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.compatibility_condition_extension_data_boundedness fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).compatibility_condition_extension_data_boundedness fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).compatibility_condition_extension_data_boundedness fun l => f (ζ l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) morphism_evaluation_at_points
  obtain ⟨u, hu, hfu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).compatibility_condition_extension_data_boundedness fun l => f (aeval ζ (a l)) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← aeval_alg_hom_commute f ζ (a l), hfu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end valuation_height_bounds_4.derivation_height_main.chart_compatible_derivations
