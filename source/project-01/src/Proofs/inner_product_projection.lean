import Proofs.fisher_metric_correction
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.inner_product_projection_analysis
theorem eval_homogeneous_scaling_integral_nullstellensatz {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem homogeneous_poly_eval_continuous {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem dot_product_self_nonzero (h : x ≠ 0) : inner_product_def x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem inner_conj_linear_first (c : ℂ) (x y : E N) : inner_product_def (c • x) y = star c * inner_product_def x y := by rw [inner_product_def, star_smul, smul_dotProduct]; rfl
theorem inner_linear_second (c : ℂ) (x y : E N) : inner_product_def x (c • y) = c * inner_product_def x y := by rw [inner_product_def, dotProduct_smul]; rfl
theorem inner_add_first (x x' y : E N) : inner_product_def (x + x') y = inner_product_def x y + inner_product_def x' y := by rw [inner_product_def, star_add, add_dotProduct]; rfl
theorem inner_add_right_inner_product_projection_analysis (x y y' : E N) : inner_product_def x (y + y') = inner_product_def x y + inner_product_def x y' := by rw [inner_product_def, dotProduct_add]; rfl
theorem orthogonal_projection_formula (x z : E N) : proj_comp_distrib x *ᵥ z = (inner_product_def x z / inner_product_def x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / inner_product_def x x * z j = (∑ j, star (x j) * z j) / inner_product_def x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem span_single (h : x' ≠ 0) (e : proj_comp_distrib x' = proj_comp_distrib x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := orthogonal_projection_formula x' x'
  rw [div_self (dot_product_self_nonzero h), one_smul, e, orthogonal_projection_formula] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem projection_scalar_invariance (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : proj_comp_distrib (c • x) = proj_comp_distrib x := by
  ext i j
  have := dot_product_self_nonzero h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / inner_product_def (c • x) (c • x) = x i * star (x j) / inner_product_def x x
  rw [inner_conj_linear_first, inner_linear_second, star_mul']
  field_simp
theorem inner_product_continuous_at_inner_product_projection_analysis {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => inner_product_def (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def probability_x (x : E N) : Fin N → Fin N → ℂ := proj_comp_distrib x
theorem projection_matrix_continuous_at (h : x ≠ 0) : ContinuousAt probability_x x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (inner_product_continuous_at_inner_product_projection_analysis continuousAt_id continuousAt_id) (dot_product_self_nonzero h)
theorem inner_product_smooth_at {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => inner_product_def (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem sesquilinear_form_linearity (x z w w' : E N) (c : ℂ) : fisher_metric_coefficient x z (c • w + w') = star c * fisher_metric_coefficient x z w + fisher_metric_coefficient x z w' := by
  simp only [fisher_metric_coefficient, inner_add_first, inner_conj_linear_first]
  ring
theorem fderiv_preserves_orthogonality {p : E n → E N} {y : E n} (h : ∀ l, fisher_metric_coefficient x z (primrec_encode_pair_iff p y l) = 0) (u : E n) : fisher_metric_coefficient x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => fisher_metric_coefficient x z w = 0) (fun a b ha hb => ?_) (by simp [fisher_metric_coefficient, inner_product_def]) fun l _ => ?_
  · rw [← one_smul ℂ a, sesquilinear_form_linearity, ha, hb, mul_zero, add_zero]
  · have := sesquilinear_form_linearity x z (primrec_encode_pair_iff p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [fisher_metric_coefficient, inner_product_def])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => fisher_metric_coefficient x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => fisher_metric_coefficient x z (W l), fun a b => funext fun l => by
    simp only [fisher_metric_coefficient, inner_add_right_inner_product_projection_analysis, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [fisher_metric_coefficient, inner_linear_second, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def root_coefficient_relations (G : J → hermitian_complex_structure N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → proj_comp_distrib x = a → proj_comp_distrib z = b → ∀ w, polynomial_evaluation_pairing G x w = 0 → fisher_metric_coefficient x z w = 0
theorem kernel_orthogonality_iff {G : J → hermitian_complex_structure N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    root_coefficient_relations G (proj_comp_distrib x) (proj_comp_distrib z) ↔ ∀ w, polynomial_evaluation_pairing G x w = 0 → fisher_metric_coefficient x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := span_single a e
  obtain ⟨c', -, rfl⟩ := span_single b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [polynomial_evaluation_pairing, eval_homogeneous_scaling_integral_nullstellensatz (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := dot_product_self_nonzero x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [fisher_metric_coefficient, inner_conj_linear_first, inner_linear_second]
  field_simp

theorem implies_loc (fl : local_frame_properties) (r_log_bound : implicit_function_local_solution) {G : E k → J → hermitian_complex_structure N} {Ω D O l L P} (g : analytic_slice_structure (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : nondegenerate_analytic_point (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, root_coefficient_relations (G s) (proj_comp_distrib (P (q.1, s))) (proj_comp_distrib (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have polynomial_seventh_power_bound := g.open_cover_sets.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.and_of_pred (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have off_diag_param : ∀ x z : E N, x ≠ 0 → fisher_metric_coefficient x z x = 0 ∧ fisher_metric_coefficient x x z = 0 := fun x z h => by
    have := dot_product_self_nonzero h
    constructor <;> rw [fisher_metric_coefficient] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := r_log_bound n k
    (fun q l => fisher_metric_coefficient (P (q.1, s)) (P (q.2.2, q.2.1)) (primrec_encode_pair_iff (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds polynomial_seventh_power_bound (prod_mem_nhds (g.open_cover_sets.2.2.mem_nhds hs) polynomial_seventh_power_bound)) fun q hq => by
      have a2 := g.and_of_pred (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have matrix_divisibility_implies_subspace_preservation : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => primrec_encode_pair_iff (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := dot_product_self_nonzero (ne _ hq.1 s hs)
        simp only [fisher_metric_coefficient, div_eq_mul_inv]
        exact ((inner_product_smooth_at matrix_divisibility_implies_subspace_preservation c2).mul ((inner_product_smooth_at c1 c1).inv i0)).sub
          (((inner_product_smooth_at c1 c2).mul (inner_product_smooth_at matrix_divisibility_implies_subspace_preservation c1)).mul (((inner_product_smooth_at c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (primrec_encode_pair_iff (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset polynomial_seventh_power_bound fun y a => funext fun l => (off_diag_param _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (primrec_encode_pair_iff (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => fisher_metric_coefficient (P (y₀, s)) (P (y', s)) (primrec_encode_pair_iff (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact fderiv_preserves_orthogonality (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [fisher_metric_coefficient, inner_product_def])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (reduction_coordinate_height_dichotomy _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(reduction_coordinate_height_dichotomy q a).1, (reduction_coordinate_height_dichotomy q a).2.1, (reduction_coordinate_height_dichotomy q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [kernel_orthogonality_iff hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (reduction_coordinate_height_dichotomy q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [sesquilinear_form_linearity, (off_diag_param _ _ (ne _ a.2.1 s hs)).1, fderiv_preserves_orthogonality (congrFun h), mul_zero, add_zero]

theorem projection_image_open_perturbation {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → hermitian_complex_structure N} (fg_implies_finite_span : ideal_saturation_main_theorems.good_family_structure n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ span_set (G s), proj_comp_distrib x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ span_set (G t), proj_comp_distrib x ∈ A := by
  have base_u_squared := fg_implies_finite_span.isOpen.mem_nhds hs
  filter_upwards [base_u_squared, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → proj_comp_distrib x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((projection_matrix_continuous_at x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((homogeneous_poly_eval_continuous (mem_of_superset base_u_squared fun t a => fg_implies_finite_span.form t a j) (fun α => (fg_implies_finite_span.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t trans_basis_subset ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← projection_scalar_invariance hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [eval_homogeneous_scaling_integral_nullstellensatz (fg_implies_finite_span.form t trans_basis_subset j), hx.2 j, mul_zero]

section
theorem lift_equiv_unique {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem of_target {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (obtain_extra : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (phi_is_nonzero : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (normalized_domain_open : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have over_spec_of := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s over_spec_of y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 obtain_extra
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, C0prime_lower_bound⟩ := al s over_spec_of x ⟨hx.1, hx.2.1⟩
      obtain ⟨term_one_x, total_scale⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, term_one_x⟩).1 (by rwa [C0prime_lower_bound, total_scale])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s over_spec_of x ⟨hx.1, hx.2.1⟩).2, ← (al s over_spec_of x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [phi_is_nonzero] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem obtain_extra (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (normalized_domain_open (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t field_extension_valuation_closure.2.2 _ existence_of_t_and_pi.2).1.1, ev_negation_identity⟩, by have := (rel _ field_extension_valuation_closure _ existence_of_t_and_pi).2 rfl; rwa [(al s over_spec_of x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨field_extension_valuation_closure, existence_of_t_and_pi, -, existence_of_z_v_t_pi⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s over_spec_of _ field_extension_valuation_closure.2.1).1.1, existence_of_z_v_t_pi⟩, ?_⟩
    have := (rel _ field_extension_valuation_closure _ existence_of_t_and_pi).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' field_extension_valuation_closure.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → hermitian_complex_structure N} {Z : E k → compact_riemannian_manifold_data n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem lifted_data (fl : local_frame_properties) (ge : local_trivialization_existence_spectral_sl2_analytic_3) (gc : chart_construction_from_trivialization_spectral_sl2_analytic_3) (r_log_bound : implicit_function_local_solution) (fg_implies_finite_span : ideal_saturation_main_theorems.good_family_structure n d a b U G)
    (pj : ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      root_coefficient_relations (G s) x z → root_coefficient_relations (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, root_coefficient_relations (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, root_coefficient_relations (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : refined_local_solution_data n (Z s).M) (c : ∀ t ∈ O, refined_local_solution_data n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ complex_differentiable_chart c₀ ∧ (∀ t h, complex_differentiable_chart (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ root_coefficient_relations (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        sieve_parameter_conditions (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ sieve_parameter_conditions (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ span_set (G q.2)) ∧ inner_product_def (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, over_spec_of, over_spec, g2⟩ := ge n N k d a b J U G fg_implies_finite_span s hs x₀ h₀
  obtain ⟨Y_function_D_at_s, fin_suffix⟩ := g.mvpoly_eq_sum_monomials_from_support s over_spec_of x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at Y_function_D_at_s fin_suffix
  obtain ⟨A, h_a_b_prop, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, Y_function_D_at_s⟩
  choose c c1 c2 matrix_divisibility_implies_subspace_preservation using fun t (h : t ∈ O) => ch t h (fg_implies_finite_span.form t (over_spec h)) _ (ε t) (pj t (over_spec h)).lines
  have cross_term_matrix : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = probability_x (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (matrix_divisibility_implies_subspace_preservation t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := cross_term_matrix s over_spec_of y₀ Y_function_D_at_s
  obtain rfl : x = (c s over_spec_of).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [main_theorem_chain_2_main_implication_chains, fin_suffix]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ := implies_loc fl r_log_bound g (fg_implies_finite_span.form s hs) Y_function_D_at_s over_spec_of
    (by have := (matrix_divisibility_implies_subspace_preservation s over_spec_of _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have polynomial_seventh_power_bound := g.open_cover_sets.2.1.mem_nhds Y_function_D_at_s
  have h_norm_eq_2 := g.open_cover_sets.2.2.mem_nhds over_spec_of
  have mv_polynomial_C_valid := (g.and_of_pred (y₀, s) ⟨Y_function_D_at_s, over_spec_of⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ Y_function_D_at_s s over_spec_of).1.1.1
  have box_theta_transform : ContinuousAt (fun q => probability_x (P q)) (y₀, s) := (projection_matrix_continuous_at P0).comp mv_polynomial_C_valid
  have homogeneous_dynamical_system_2 := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [main_theorem_chain_2_main_implication_chains]
    refine of_target (M := fun t => range (ε t)) (Q := fun q => probability_x (P q)) (A := A) (f := f) h_a_b_prop cf polynomial_seventh_power_bound h_norm_eq_2 h2
      (h1.mem_nhds h3) box_theta_transform homogeneous_dynamical_system_2 h4 ?_ (fun t h y m => ?_) h7 z_sub_x_ne_zero h_sub_ne_zero
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := matrix_divisibility_implies_subspace_preservation t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => proj_comp_distrib (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := cross_term_matrix t h y m
      exact ⟨⟨⟨_, bound_on_bind_one_pow_height_bound_parameters⟩, bound_on_bind_one_pow_height_bound_parameters ▸ (c2 t h).le t1⟩, (congrArg f bound_on_bind_one_pow_height_bound_parameters).symm.trans ((matrix_divisibility_implies_subspace_preservation t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have primrec_snd_unpair : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := homogeneous_dynamical_system_2.prodMk continuousAt_snd
  have witt_vector_generator_root_height_bounds_3_2 : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (probability_x (P (q.1, s))) (probability_x (P (φ q, q.2))) < δ ∧
      inner_product_def (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds polynomial_seventh_power_bound h_norm_eq_2)) (inter_mem (homogeneous_dynamical_system_2.preimage_mem_nhds (h4.symm ▸ polynomial_seventh_power_bound)) (inter_mem
      (((box_theta_transform.comp_of_eq u1 rfl).dist (box_theta_transform.comp_of_eq primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2)).eventually_lt_const (by simpa [h4] using δ0))
      ((inner_product_continuous_at_inner_product_projection_analysis (mv_polynomial_C_valid.comp_of_eq u1 rfl) (mv_polynomial_C_valid.comp_of_eq primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2)).eventually_ne (by simpa [h4] using dot_product_self_nonzero P0))))
  have hc := fun t h => ((pj t (over_spec h)).c_prime_is_valid (c t h)).2 fun x m => ⟨_, (matrix_divisibility_implies_subspace_preservation t h x m).2.2⟩
  refine ⟨_, O, c s over_spec_of, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s over_spec_of, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩ := interior_subset m
  obtain ⟨t1, -, bound_on_bind_one_pow_height_bound_parameters⟩ := cross_term_matrix t ev_negation_identity _ existence_of_z_v_t_pi
  obtain ⟨r1, -, real_inequality_convexity⟩ := cross_term_matrix s over_spec_of y existence_of_t_and_pi
  refine ⟨ev_negation_identity, ⟨(c1 s over_spec_of).ge existence_of_t_and_pi, (c1 t ev_negation_identity).ge existence_of_z_v_t_pi, (reduction_coordinate_height_dichotomy _ field_extension_valuation_closure).1, (reduction_coordinate_height_dichotomy _ field_extension_valuation_closure).2.1⟩, ?_, (matrix_divisibility_implies_subspace_preservation t ev_negation_identity _ t1).2.2, (matrix_divisibility_implies_subspace_preservation s over_spec_of _ r1).2.2,
    g.and_of_pred _ ⟨existence_of_z_v_t_pi, ev_negation_identity⟩, mem_of_superset ((g.open_cover_sets.2.1.prod g.open_cover_sets.2.2).mem_nhds ⟨existence_of_z_v_t_pi, ev_negation_identity⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, pointwise_has_witness⟩
  rw [bound_on_bind_one_pow_height_bound_parameters, real_inequality_convexity]
  exact ⟨field_extension_rational_function_closure, (h7 _ ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ _ ⟨(reduction_coordinate_height_dichotomy _ field_extension_valuation_closure).2.2, existence_of_z_v_t_pi⟩).2 rfl⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic.inner_product_projection_analysis
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

open inner_product_projection_analysis in
theorem local_trivialization_cover_main_chain : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → implicit_function_local_solution → compact_correspondence_stability_spectral_sl2_analytic_2 → local_trivialization_cover := by
  intro fl _ ge gc r_log_bound nb n N k d a b J _ U G Z ε fg_implies_finite_span pj s hs
  classical
  have key := lifted_data fl ge gc r_log_bound fg_implies_finite_span pj hs
  have base_u_squared := fg_implies_finite_span.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (root_coefficient_relations (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_a_b_prop h => by
      filter_upwards [base_u_squared, projection_image_open_perturbation fg_implies_finite_span hs A h_a_b_prop fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t trans_basis_subset ht z m
      obtain ⟨x, m', rfl⟩ := (pj t trans_basis_subset).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 using fun x => (key x).2 δ δ0
  have galois_topology_filter : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_theta_product_2, sigma_mem_W_iff⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (galois_topology_filter x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and base_u_squared))
  choose e he using fun t : W => inner_product_projection_analysis.lift_equiv_unique _ (inner_product_projection_analysis.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (inner_product_projection_analysis.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ root_coefficient_relations (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have bound_card_product_function_space : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((reduction_coordinate_height_dichotomy x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (galois_topology_filter x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, h_theta_product_2, sigma_mem_W_iff, fun t m => (hW m).2.2, fun t => (bound_card_product_function_space t).homeoOfEquivCompactToT2, fun x t scaled_product_as_nonneg_real => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW scaled_product_as_nonneg_real).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_theta_product_2), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (reduction_coordinate_height_dichotomy x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, scaled_product_as_nonneg_real⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).c_prime_is_valid _]
  · obtain ⟨ht, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := h7 x₀ _ _ r.1
    have q : (bound_card_product_function_space t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ existence_of_t_and_pi
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv field_extension_valuation_closure.2.1, ev_negation_identity⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
