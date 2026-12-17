import Proofs.smooth_chart_pullback

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.operator_lift_algebra
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n} {K : cone_data_transcendence_cone_existence G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem exists_implies_lifted_exists (h : ∃ X, K.commutes_with_family X a) : K.commutes_with_family (K.lift_operator a) a := by
  rw [cone_data_transcendence_cone_existence.lift_operator, dif_pos h]
  exact h.choose_spec
theorem floor_div_unique (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) : K.commutes_with_family (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem sub_2 (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) : K.commutes_with_family (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.commutes_with_family X a) : K.commutes_with_family (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) : K.commutes_with_family (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem const_nat_is_pred (c : ℂ) : K.commutes_with_family (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem eval_analytic_at (f : Polynomial ℂ) (h : K.commutes_with_family X a) : K.commutes_with_family (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem combine_functions (h : K.commutes_with_family X a) : K.commutes_with_family (sign_of_bool n X) fun x => sign_of_bool n (a x) := by
  simpa only [map_sum, map_smul, sign_of_bool, probability_x] using eval_analytic_at (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) k) h

theorem mk (h : ∀ s, locally_smooth_on_charts (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.commutes_with_family X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem compact_set_of_matrices {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (g_at_base : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (g_at_base u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : refined_local_solution_data n Z.M → E n → F} (R' : refined_local_solution_data n Z.M → E n → F) (hs : ∀ x : Z.M, smooth_chart_with_positive_determinant (chartAt (E n) x))
    (h : ∀ c, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem primrec_fst_of_tuple {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem mu_smul {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem additive_operator_lift_algebra (c : refined_local_solution_data n Z.M) (y : E n) : G.bundle_endomorphism_rep (a + b) c y = G.bundle_endomorphism_rep a c y + G.bundle_endomorphism_rep b c y := by simp only [clifford_module_structure.bundle_endomorphism_rep, Pi.add_apply, mul_add, add_mul]
theorem gate_eval_scalar_mul (r : ℂ) (c : refined_local_solution_data n Z.M) (y : E n) : G.bundle_endomorphism_rep (r • a) c y = r • G.bundle_endomorphism_rep a c y := by simp only [clifford_module_structure.bundle_endomorphism_rep, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem Q_to_B (w : ∀ j, weight_data G.N (G.a j) 1 ∧ weight_data G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.vec_val_eq_is_prop f y) - G.vec_val_eq_is_prop g y = G.a_evaluation f y - G.b_evaluation f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, primrec_list_int_get j g y = G.N (primrec_list_int_get j f y) ∧ power_basis_from_adjoin j g y = G.N (power_basis_from_adjoin j f y) := fun j => by simp [primrec_list_int_get, power_basis_from_adjoin, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem pair_of_fin2 (c : refined_local_solution_data n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.d_minus s)) c y = q ∧ G.rep (K.ι (K.P.d_plus s)) c y = p := by
  have e1 : K.P.d_minus s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.d_plus s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, clifford_module_structure.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end ideal_saturation_main_theorems.spectral_sl2_analytic.operator_lift_algebra
