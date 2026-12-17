import Proofs.directional_derivative_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.frechet_analytic_derivatives
open Complex Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {σ : ℂ ≃+* ℂ} {τ : ι → ι} {p p' : E}
  {F F' G G' : E → ℂ} {x : ι}

theorem iterated_derivative_cons_frechet_analytic_derivatives (w : List ι) : cons_vector_def V (x :: w) F = dvd_map V x (cons_vector_def V w F) := rfl
theorem iterated_derivative_snoc (w : List ι) : cons_vector_def V (w ++ [x]) F = cons_vector_def V w (dvd_map V x F) := List.foldr_append
theorem derivative_respects_eventual_eq (h : F =ᶠ[𝓝 p] G) : dvd_map V x F =ᶠ[𝓝 p] dvd_map V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => congrArg (· (V x q)) e
theorem function_agreement_preserves_evaluation (h : F =ᶠ[𝓝 p] G) (w : List ι) : cons_vector_def V w F =ᶠ[𝓝 p] cons_vector_def V w G := by
  induction w with
  | nil => exact h
  | cons x w ih => exact derivative_respects_eventual_eq ih
theorem single_var_derivative_of_const (a : ℂ) : dvd_map V x (fun _ => a) = 0 := funext fun q => by simp [dvd_map]
theorem eval_snd_map (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ F q ∧ DifferentiableAt ℂ G q :=
  (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun _ a => ⟨a.1.differentiableAt, a.2.differentiableAt⟩
theorem frechet_deriv_add (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : dvd_map V x (F + G) =ᶠ[𝓝 p] dvd_map V x F + dvd_map V x G :=
  (eval_snd_map h k).mono fun q a => congrArg (· (V x q)) (fderiv_add a.1 a.2)
theorem frechet_deriv_neg : dvd_map V x (-F) = -dvd_map V x F := funext fun q => congrArg (· (V x q)) (fderiv_neg (𝕜 := ℂ) (f := F) (x := q))
theorem frechet_deriv_mul (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : dvd_map V x (F * G) =ᶠ[𝓝 p] F * dvd_map V x G + G * dvd_map V x F :=
  (eval_snd_map h k).mono fun q a => congrArg (· (V x q)) (fderiv_mul a.1 a.2)
theorem frechet_deriv_inv (h : AnalyticAt ℂ F p) (n : F p ≠ 0) : dvd_map V x F⁻¹ =ᶠ[𝓝 p] -(F⁻¹ * F⁻¹ * dvd_map V x F) := by
  have e := h.continuousAt.eventually_ne n
  have o : F * F⁻¹ =ᶠ[𝓝 p] fun _ => 1 := e.mono fun q a => mul_inv_cancel₀ a
  filter_upwards [e, (frechet_deriv_mul (V := V) (x := x) h (h.inv n)).symm.trans (derivative_respects_eventual_eq o)] with q a b
  rw [single_var_derivative_of_const] at b
  have b : F q * dvd_map V x F⁻¹ q + (F q)⁻¹ * dvd_map V x F q = 0 := b
  show _ = -((F q)⁻¹ * (F q)⁻¹ * dvd_map V x F q)
  linear_combination (F q)⁻¹ * b - dvd_map V x F⁻¹ q * mul_inv_cancel₀ a
theorem analytic_equivariance.val (h : analytic_equivariance V σ τ p p' F F') : σ (F p) = F' p' := h.2.2 []
theorem analytic_equivariance.congr (h : analytic_equivariance V σ τ p p' F F') (a : F =ᶠ[𝓝 p] G) (b : F' =ᶠ[𝓝 p'] G') : analytic_equivariance V σ τ p p' G G' :=
  ⟨h.1.congr a, h.2.1.congr b, fun w => by rw [← (function_agreement_preserves_evaluation a w).eq_of_nhds, ← (function_agreement_preserves_evaluation b _).eq_of_nhds, h.2.2]⟩

variable [FiniteDimensional ℂ E] (analytic : ∀ x p, AnalyticAt ℂ (V x) p)
include analytic
theorem frechet_deriv_analytic (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (dvd_map V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv (analytic x p)
theorem iterated_deriv_analytic (h : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (cons_vector_def V w F) p := by
  induction w with
  | nil => exact h
  | cons x w ih => exact frechet_deriv_analytic analytic ih
theorem analytic_equivariance.dvd_map (h : analytic_equivariance V σ τ p p' F F') (x : ι) : analytic_equivariance V σ τ p p' (dvd_map V x F) (dvd_map V (τ x) F') :=
  ⟨frechet_deriv_analytic analytic h.1, frechet_deriv_analytic analytic h.2.1, fun w => by rw [← iterated_derivative_snoc, ← iterated_derivative_snoc, h.2.2, List.map_append]; rfl⟩
omit analytic in
theorem analytic_map_subring_closure (T : Set ((E → ℂ) × (E → ℂ))) (h : ∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
    ∀ x, ∃ b ∈ Subring.closure T, dvd_map V x a.1 =ᶠ[𝓝 p] b.1 ∧ dvd_map V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ a ∈ Subring.closure T, analytic_equivariance V σ τ p p' a.1 a.2 := by
  have k : ∀ a ∈ Subring.closure T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
      ∀ x, ∃ b ∈ Subring.closure T, dvd_map V x a.1 =ᶠ[𝓝 p] b.1 ∧ dvd_map V (τ x) a.2 =ᶠ[𝓝 p'] b.2 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨analyticAt_const, analyticAt_const, map_zero σ, fun x =>
        ⟨0, zero_mem _, .of_eq (single_var_derivative_of_const 0), .of_eq (single_var_derivative_of_const 0)⟩⟩
    | one => exact ⟨analyticAt_const, analyticAt_const, map_one σ, fun x =>
        ⟨0, zero_mem _, .of_eq (single_var_derivative_of_const 1), .of_eq (single_var_derivative_of_const 1)⟩⟩
    | add a b _ _ u v =>
      refine ⟨u.1.add v.1, u.2.1.add v.2.1, (map_add σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨c + d, add_mem c0 d0, (frechet_deriv_add u.1 v.1).trans (c1.add d1), (frechet_deriv_add u.2.1 v.2.1).trans (c2.add d2)⟩
    | neg a _ u =>
      refine ⟨u.1.neg, u.2.1.neg, (map_neg σ _).trans (congrArg _ u.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      exact ⟨-c, neg_mem c0, (EventuallyEq.of_eq frechet_deriv_neg).trans c1.neg, (EventuallyEq.of_eq frechet_deriv_neg).trans c2.neg⟩
    | mul a b a0 index_three u v =>
      refine ⟨u.1.mul v.1, u.2.1.mul v.2.1, (map_mul σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨a * d + b * c, add_mem (mul_mem a0 d0) (mul_mem index_three c0),
        (frechet_deriv_mul u.1 v.1).trans ((EventuallyEq.rfl.mul d1).add (EventuallyEq.rfl.mul c1)),
        (frechet_deriv_mul u.2.1 v.2.1).trans ((EventuallyEq.rfl.mul d2).add (EventuallyEq.rfl.mul c2))⟩
  refine fun a ha => ⟨(k a ha).1, (k a ha).2.1, fun w => ?_⟩
  have : ∃ b ∈ Subring.closure T, cons_vector_def V w a.1 =ᶠ[𝓝 p] b.1 ∧ cons_vector_def V (w.map τ) a.2 =ᶠ[𝓝 p'] b.2 := by
    induction w with
    | nil => exact ⟨a, ha, .rfl, .rfl⟩
    | cons x w ih =>
      obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := ih
      obtain ⟨c, c0, c1, c2⟩ := (k b index_three).2.2.2 x
      exact ⟨c, c0, (derivative_respects_eventual_eq bound_iterated).trans c1, (derivative_respects_eventual_eq k_leq_R_bound).trans c2⟩
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := this
  rw [bound_iterated.eq_of_nhds, k_leq_R_bound.eq_of_nhds, (k b index_three).2.2.1]
theorem val_adjugate (a : (E → ℂ) × (E → ℂ)) (h1 : AnalyticAt ℂ a.1 p) (h2 : AnalyticAt ℂ a.2 p') (h3 : σ (a.1 p) = a.2 p')
    (h : ∀ x, ∃ b ∈ Subring.closure (insert a {a | analytic_equivariance V σ τ p p' a.1 a.2}),
      dvd_map V x a.1 =ᶠ[𝓝 p] b.1 ∧ dvd_map V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ b ∈ Subring.closure (insert a {a | analytic_equivariance V σ τ p p' a.1 a.2}), analytic_equivariance V σ τ p p' b.1 b.2 :=
  analytic_map_subring_closure _ (by
    rintro b (rfl | hb)
    · exact ⟨h1, h2, h3, h⟩
    · exact ⟨hb.1, hb.2.1, analytic_equivariance.val hb, fun x => ⟨(_, _), Subring.subset_closure (Or.inr (analytic_equivariance.dvd_map analytic hb x)), .rfl, .rfl⟩⟩)
theorem const (a : ℂ) : ∀ b ∈ Subring.closure (insert ((fun _ => a : E → ℂ), (fun _ => σ a : E → ℂ))
    {a | analytic_equivariance V σ τ p p' a.1 a.2}), analytic_equivariance V σ τ p p' b.1 b.2 :=
  val_adjugate analytic _ analyticAt_const analyticAt_const rfl fun _ => ⟨0, zero_mem _, .of_eq (single_var_derivative_of_const _), .of_eq (single_var_derivative_of_const _)⟩
theorem analytic_equivariance.action_preserves_membership (h : analytic_equivariance V σ τ p p' F F') (n : F p ≠ 0) : analytic_equivariance V σ τ p p' F⁻¹ F'⁻¹ :=
  have n' : F' p' ≠ 0 := analytic_equivariance.val h ▸ (map_ne_zero σ).2 n
  have m := Subring.subset_closure (Set.mem_insert (F⁻¹, F'⁻¹) {a : (E → ℂ) × (E → ℂ) | analytic_equivariance V σ τ p p' a.1 a.2})
  val_adjugate analytic (F⁻¹, F'⁻¹) (h.1.inv n) (h.2.1.inv n') ((map_inv₀ σ _).trans (congrArg _ (analytic_equivariance.val h))) (fun x =>
    ⟨-((F⁻¹, F'⁻¹) * (F⁻¹, F'⁻¹) * (_, _)), neg_mem (mul_mem (mul_mem m m) (Subring.subset_closure (Or.inr (analytic_equivariance.dvd_map analytic h x)))),
      frechet_deriv_inv h.1 n, frechet_deriv_inv h.2.1 n'⟩) _ m

omit analytic in
theorem row_update_single (h : AnalyticAt ℂ F p) (z : ∀ w : List E, cons_vector_def (fun v _ => v) w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p height_zero_real] with q hq
  have l : ∀ t : ℂ, HasDerivAt (fun t : ℂ => p + t • (q - p)) (q - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have p_adic_prime_nonzero : Tendsto (fun t : ℂ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by simpa using (l 0).continuousAt.tendsto
  have a : AnalyticOnNhd ℂ (fun t : ℂ => F (p + t • (q - p))) (Metric.closedBall 0 1) := fun t ht =>
    (hr _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 ht)).trans_lt
        (mem_ball_iff_norm.1 hq))).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have it : ∀ k, iteratedDeriv k (fun t : ℂ => F (p + t • (q - p))) =ᶠ[𝓝 0]
      fun t => cons_vector_def (fun v _ => v) (List.replicate k (q - p)) F (p + t • (q - p)) := fun k => by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans ((p_adic_prime_nonzero.eventually (iterated_deriv_analytic (fun _ _ => analyticAt_const) h _).eventually_analyticAt).mono
        fun t ht => (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (l t)).deriv)
  have a0 := a 0 (Metric.mem_closedBall_self zero_le_one)
  have := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
    (Metric.mem_closedBall_self zero_le_one) (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a0).2 fun k _ => by
        rw [(it k).eq_of_nhds, zero_smul, add_zero, z])) (mem_closedBall_zero_iff.2 norm_one.le)
  simpa using this
theorem adic_complete_add_hom_zero (s : Function.Surjective fun x => V x p) (h : AnalyticAt ℂ F p) (z : ∀ w, cons_vector_def V w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  have := FiniteDimensional.complete ℂ E
  let b := Module.finBasis ℂ E
  choose X hX using fun i => s (b i)
  let M : E → E →L[ℂ] E := fun q => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (V (X i) q)
  have projector_pair_structure : ∀ q v, M q v = ∑ i, b.repr v i • V (X i) q := fun q v => by simp [M]
  have good_point_struct : M p = 1 := ContinuousLinearMap.ext fun v => by
    rw [projector_pair_structure]
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (hX i)).trans (b.sum_repr v)
  have is_admissible_triple_idempotent_eigenvalue_bounds : AnalyticAt ℂ M p := Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ E E (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _).comp (analytic _ p)
  have Mi : AnalyticAt ℂ (fun q => Ring.inverse (M q)) p := (analyticAt_inverse (1 : (E →L[ℂ] E)ˣ)).comp_of_eq is_admissible_triple_idempotent_eigenvalue_bounds good_point_struct
  have is_homomorphism_on : ∀ᶠ q in 𝓝 p, IsUnit (M q) := is_admissible_triple_idempotent_eigenvalue_bounds.continuousAt.eventually (Units.isOpen.mem_nhds (good_point_struct ▸ isUnit_one))
  have m := fun (u : E → ℂ) w (a : AnalyticAt ℂ u p) => Subring.subset_closure (s := {a : (E → ℂ) × (E → ℂ) |
    a.1 = 0 ∧ ∃ u w, AnalyticAt ℂ u p ∧ a.2 = u * cons_vector_def V w F}) (a := (0, u * cons_vector_def V w F)) ⟨rfl, u, w, a, rfl⟩
  have k := analytic_map_subring_closure (V := fun (v : E) (_ : E) => v) (σ := .refl ℂ) (τ := id) (p := p) (p' := p) _ (by
    rintro ⟨_, _⟩ ⟨rfl, u, w, a, rfl⟩
    have j := iterated_deriv_analytic analytic h w
    refine ⟨analyticAt_const, a.mul j, ((congrArg (u p * ·) (z w)).trans (mul_zero _)).symm, fun v => ⟨_, add_mem
      (sum_mem fun i (_ : i ∈ Finset.univ) => m (u * fun q => b.repr (Ring.inverse (M q) v) i) (X i :: w) (a.mul
        ((((LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℂ E v)).analyticAt _).comp Mi)))
      (m _ w (frechet_deriv_analytic (V := fun (v : E) (_ : E) => v) (x := v) (fun _ _ => analyticAt_const) a)),
      .of_eq ((single_var_derivative_of_const 0).trans (by simp [Prod.fst_sum])), (frechet_deriv_mul a j).trans (is_homomorphism_on.mono fun q hq => ?_)⟩⟩
    have e : v = ∑ i, b.repr (Ring.inverse (M q) v) i • V (X i) q :=
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq) v).symm.trans (projector_pair_structure q _)
    have e' := congrArg (fderiv ℂ (cons_vector_def V w F) q) e
    simp only [map_sum, map_smul, smul_eq_mul] at e'
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, iterated_derivative_cons_frechet_analytic_derivatives, dvd_map, id, e',
      Finset.mul_sum, mul_assoc, mul_comm (cons_vector_def V w F q)]) _ (m 1 [] analyticAt_const)
  refine row_update_single h fun w => ?_
  have e := k.2.2 w
  rw [List.map_id, show (1 : E → ℂ) * cons_vector_def V [] F = F from one_mul F] at e
  rw [← e]
  have : cons_vector_def (fun (v : E) (_ : E) => v) w 0 = 0 := by
    clear e
    induction w with
    | nil => rfl
    | cons x w ih => rw [iterated_derivative_cons_frechet_analytic_derivatives, ih]; exact single_var_derivative_of_const 0
  exact congrFun this p
theorem analytic_equivariance.integrable_zero_2 (h : analytic_equivariance V σ τ p p' F F') (s : Function.Surjective fun x => V (τ x) p') (z : F =ᶠ[𝓝 p] 0) : F' =ᶠ[𝓝 p'] 0 :=
  adic_complete_add_hom_zero (V := fun x => V (τ x)) (fun _ => analytic _) s h.2.1 fun w => by
    have : cons_vector_def V w 0 = 0 := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [iterated_derivative_cons_frechet_analytic_derivatives, ih]; exact single_var_derivative_of_const 0
    have e := h.2.2 w
    rw [(function_agreement_preserves_evaluation z w).eq_of_nhds, this] at e
    exact (congrFun (List.foldr_map (f := τ) (g := galois_descent_framework.dvd_map V) (l := w) (init := F')) p').symm.trans (e.symm.trans (map_zero σ))
theorem pull {Φ : E → E} (a : AnalyticAt ℂ Φ p) (e : Φ p = p') (h : ∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q))
    (f : AnalyticAt ℂ F p') : analytic_equivariance V (.refl ℂ) τ p p' (F ∘ Φ) F :=
  analytic_map_subring_closure {a | AnalyticAt ℂ a.2 p' ∧ a.1 = a.2 ∘ Φ} (by
    rintro ⟨H, G⟩ ⟨g, r⟩
    obtain rfl : H = G ∘ Φ := r
    refine ⟨g.comp_of_eq a e, g, congrArg G e, fun x => ⟨(_, _), Subring.subset_closure ⟨frechet_deriv_analytic analytic g, rfl⟩, ?_, .rfl⟩⟩
    filter_upwards [h x, a.eventually_analyticAt, (e ▸ a.continuousAt.tendsto).eventually g.eventually_analyticAt] with q u v w
    exact (DFunLike.congr_fun (fderiv_comp q w.differentiableAt v.differentiableAt) _).trans (congrArg (fderiv ℂ G (Φ q)) u))
    (F ∘ Φ, F) (Subring.subset_closure ⟨f, rfl⟩)

omit analytic in
theorem analytic_continuation_relation_proof : analytic_continuation_relation := fun _ _ _ _ _ _ analytic _ _ _ _ =>
  ⟨⟨_, fun a => ⟨const analytic 0 a, fun h => Subring.subset_closure (Or.inr h)⟩⟩,
    fun a => const analytic a _ (Subring.subset_closure (Or.inl rfl)),
    fun _ _ h => ⟨analytic_equivariance.dvd_map analytic h, analytic_equivariance.action_preserves_membership analytic h, fun _ _ => analytic_equivariance.congr h, analytic_equivariance.integrable_zero_2 analytic h⟩,
    fun T h a ha => analytic_map_subring_closure T h a (Subring.subset_closure ha), fun _ a e h _ => pull analytic a e h⟩

end almost_complex_lattice_automorphic.galois_descent_framework.frechet_analytic_derivatives
