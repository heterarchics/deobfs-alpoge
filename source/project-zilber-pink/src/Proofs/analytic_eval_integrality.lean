import Proofs.bessel_inequality_setup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
open MvPolynomial W W.weighted_homogeneous_constructions A V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra}
theorem map_int_to_rat : combined_structural_conditions_analytic_coordinate_subalgebra ≤ algebraic_closure_Q_in_C.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem cluster_set_def (h : int_weight_to_lie ω f = 0) (m : v ∈ good_point_structure_analytic_rigidity_jet_transfer ω) : int_weight_to_lie v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show combined_structural_conditions_analytic_coordinate_subalgebra →+* algebraic_closure_Q_in_C from Subring.inclusion map_int_to_rat) f) = int_weight_to_lie v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (zero_locus_characterization.1 m _ ((a ω).trans h))
theorem evaluation_map_composed {R : Type} [CommRing R] (φ : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra →+* R) (P : Polynomial (MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem theorem_eval_vanishes_eval2_rename (P : Polynomial (MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra)) (o : κ) :
    int_weight_to_lie v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (int_weight_to_lie (v ∘ j)) (v o) := by
  rw [evaluation_map_composed, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev integer_cast_bound_at_level : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra →+* MvPolynomial κ ℂ := map combined_structural_conditions_analytic_coordinate_subalgebra.subtype
theorem eval_homomorphism_eq : eval v (integer_cast_bound_at_level f) = int_weight_to_lie v f := eval_map _ _ _
theorem surj_onto_image (hi : AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j)) (h : ∀ o, bounded_height_algebraic_element B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, v ∘ j = x := extension_preserves_projection hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map integer_cast_bound_at_level, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => eval_homomorphism_eq)).trans
    ((theorem_eval_vanishes_eval2_rename P o).symm.trans (cluster_set_def ((theorem_eval_vanishes_eval2_rename P o).trans b) m)))⟩

theorem spectral_gap_data.mono (h : spectral_gap_data B Q f) (a : B ≤ B') (b : Q ≤ Q') : spectral_gap_data B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem spectral_gap_data.mul (h : spectral_gap_data B Q f) (h' : spectral_gap_data B' Q' g) : spectral_gap_data (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem spectral_gap_data.height_prod_le {s : Finset Λ} {f : Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} (h : ∀ i, spectral_gap_data B Q (f i)) : spectral_gap_data (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using spectral_gap_data.mul (h a) ih
instance : Algebra.IsIntegral ℤ combined_structural_conditions_analytic_coordinate_subalgebra := ⟨fun x => (isIntegral_algHom_iff combined_structural_conditions_analytic_coordinate_subalgebra.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem evaluation_degree_bound_weighted_homogeneity_evaluation_integrality (h : ∀ o, bounded_height_algebraic_element B Q (ω o) (ω ∘ j)) (e_base_sequence : 0 ≤ B) (m : v ∈ good_point_structure_analytic_rigidity_jet_transfer ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : spectral_gap_data B' Q' f) : bounded_integral_element_conjecture_hypothesis_coercions (B' + Q' * (B + Q * G + 1)) (int_weight_to_lie v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → combined_structural_conditions_analytic_coordinate_subalgebra), int_weight_to_lie (fun i => (u i : ℂ)) = combined_structural_conditions_analytic_coordinate_subalgebra.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg combined_structural_conditions_analytic_coordinate_subalgebra.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (int_weight_to_lie u) = twisted_eval_hom σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 two_pow_le_ack_three using h
  replace p2 := fun o => (theorem_eval_vanishes_eval2_rename (P o) o).symm.trans (cluster_set_def ((theorem_eval_vanishes_eval2_rename (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ combined_structural_conditions_analytic_coordinate_subalgebra := fun o => isIntegral_trans (A := combined_structural_conditions_analytic_coordinate_subalgebra) _ ⟨_, (p1 o).map (eval fun i => (n i : combined_structural_conditions_analytic_coordinate_subalgebra)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (two_pow_le_ack_three o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev w_is_grade_zero : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev mu_applied_to_base (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def homogenize_with_none (k : ℕ) (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype) (X ∘ some) f
theorem homogenize_is_weighted_homogeneous (k : ℕ) (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) : IsWeightedHomogeneous w_is_grade_zero (homogenize_with_none k f) k := by
  have : IsWeightedHomogeneous w_is_grade_zero (eval₂Hom (C.comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ w_is_grade_zero (some o))
  simpa [homogenize_with_none] using ((isWeightedHomogeneous_X ℂ w_is_grade_zero none).pow k).mul this
theorem homogenize_alg_hom_eval (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) :
    χ (homogenize_with_none k f) = χ (X none) ^ k * int_weight_to_lie (fun o => χ (X (some o))) f := by
  rw [homogenize_with_none, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem eval_homogenize_eq_eval (k : ℕ) (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) : eval (mu_applied_to_base v) (homogenize_with_none k f) = int_weight_to_lie v f := by simpa using homogenize_alg_hom_eval (aeval (mu_applied_to_base v)) k f
theorem vanishing_iff_original {k : ℕ} : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base (homogenize_with_none k f) = 0 ↔ int_weight_to_lie ω f = 0 := by
  simp only [weighted_homogeneous_kernel_iff_vanishes_on_u (homogenize_is_weighted_homogeneous k f), eval_homogenize_eq_eval]
  exact ⟨fun h => h _ (mem_ball_self_2 ω), fun h _ => cluster_set_def h⟩
theorem total_degree_linear_combination_bound [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (p_lifts_to_ring M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem transform_preserves_total_degree (h : f.totalDegree ≤ Q) : (integer_cast_bound_at_level f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base
theorem theta_image_set {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (homogenize_with_none k f) = 0 ↔ int_weight_to_lie ω f = 0)
    (hd : ∀ o, bounded_height_algebraic_element B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} (index_three : int_weight_to_lie ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', int_weight_to_lie ω (b l') ≠ 0 ∧ int_weight_to_lie ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : weighted_homogeneous_constructions.compatible_subring_structure T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (homogenize_with_none 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra →+* 𝔄, (∀ k f, φ (homogenize_with_none k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype) (X ∘ some)),
    fun k f => by rw [homogenize_with_none, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (homogenize_with_none 1 (b l₂)) - φ (homogenize_with_none 1 (b l₁))) * ψ (X (j i)) = φ (homogenize_with_none 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((theorem_eval_vanishes_eval2_rename P o).trans p2)
    rw [l, pow_zero, one_mul, evaluation_map_composed, show ψ.comp C = (algebraMap ℂ _).comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 index_three))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def diophantine_approximation_condition_form_preservation_diophantine (a p h : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (b : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω,
  int_weight_to_lie v (b none) ≠ 0 → int_weight_to_lie v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖int_weight_to_lie v (b l) / int_weight_to_lie v (b none)‖ ≤ ρ) →
    ‖int_weight_to_lie v a / int_weight_to_lie v (b none) ^ k‖ ^ N * ‖int_weight_to_lie v p‖ ≤ K * ρ ^ (k * N + k') * ‖int_weight_to_lie v h‖
variable {a p h : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} {b : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} {Δ k k' : ℕ}
theorem grow_function (H : diophantine_approximation_condition_form_preservation_diophantine ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : PerfectoidData (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base →ₐ[ℂ] ℂ,
    χ (Φ ω (homogenize_with_none (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (homogenize_with_none 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (homogenize_with_none k a))‖ ^ N * ‖χ (Φ ω (homogenize_with_none (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (homogenize_with_none 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (homogenize_with_none k f)) = _ := homogenize_alg_hom_eval (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ good_point_structure_analytic_rigidity_jet_transfer ω := fun P q => by
    have := congrArg χ ((cayley_transform_equation (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using adic_complete_add_hom_zero.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖int_weight_to_lie v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖int_weight_to_lie v a‖ / ‖int_weight_to_lie v (b none)‖ ^ k) ^ N * ‖int_weight_to_lie v p‖ * (‖u‖ * ‖int_weight_to_lie v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖int_weight_to_lie v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖int_weight_to_lie v (b none)‖)) ^ (k * N + k') * ‖int_weight_to_lie v h‖ * (‖u‖ * ‖int_weight_to_lie v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem algebraic_independence_of_images (h : ∀ x, ∃ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (homogenize_with_none 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (alg_indep_iff_poly_vanishes fun _ => homogenize_is_weighted_homogeneous 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases y0_in_domain_X : y 0 = 0
    · simp [y0_in_domain_X]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, weighted_homogeneous_vanishes_on_zero_set q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [eval_homogenize_eq_eval]) fun i => by
      simp [eval_homogenize_eq_eval, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ y0_in_domain_X])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem integer_bound [Fintype Λ] (hi : AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j)) (hd : ∀ o, bounded_height_algebraic_element B Q (ω o) (ω ∘ j))
    (dg : filtered_ring_structure_witt_verschiebung_filtration (good_point_structure_analytic_rigidity_jet_transfer ω) 1 (fun v i => int_weight_to_lie v (b i)) e Δ) (index_three : int_weight_to_lie ω (b none) ≠ 0) (p0 : int_weight_to_lie ω p ≠ 0)
    (hx : ∀ i, ∃ l l', int_weight_to_lie ω (b l') ≠ 0 ∧ int_weight_to_lie ω ((b l' - b l) * X (j i) - b l') = 0) (H : diophantine_approximation_condition_form_preservation_diophantine ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      is_good_basis (good_point_structure_analytic_rigidity_jet_transfer ω) (fun v => p_lifts_to_ring M fun i => int_weight_to_lie v (b i)) ∧ Int (good_point_structure_analytic_rigidity_jet_transfer ω) Set.univ k (int_weight_to_lie · a) fun v => p_lifts_to_ring M fun i => int_weight_to_lie v (b i) := by
  have : IsDomain (PerfectoidData (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base) := weighted_eval_range_is_domain (by
    rw [show mu_applied_to_base = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact divisor_x_is_variable ω w_is_grade_zero _) ⟨_, mem_ball_self_2 ω⟩
  have : Algebra.FiniteType ℂ (PerfectoidData (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base) := .of_surjective _ weighted_eval_alg_hom_surjective
  obtain ⟨M, m1, double_poly_map⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (homogenize_with_none 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, l_fixes_vector_c⟩ := floor_log_theta_inverse_over_f dg 1 (fun o => o.elim (X i) (p_lifts_to_ring M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, determinant_weighted_homogeneous _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← eval_homogenize_eq_eval 1] at l_fixes_vector_c
    replace l_fixes_vector_c := height_ratio_of_proportional.2 ((eval_weighted_homogeneous_substitution _ w_is_grade_zero mu_applied_to_base (fun i => homogenize_is_weighted_homogeneous 1 (b i)) _).trans l_fixes_vector_c)
    simpa only [AlgHom.comp_apply, aeval_X, map_ex_commutes_with] using alg_hom_aeval_option_commute ((Φ ω).comp (aeval fun i => homogenize_with_none 1 (b i))) l_fixes_vector_c) Finset.univ
  have s := determinant_weighted_homogeneous w_is_grade_zero M _ fun i => homogenize_is_weighted_homogeneous 1 (b i)
  obtain ⟨a1, G, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := algebraic_independence_criterion_algebraic_independence_zero_locus _ _ (algebraic_independence_of_images (surj_onto_image hi hd)) _ (fun T c t i => double_poly_map T c t i (Finset.mem_univ i)) 
    (fun T c t r => gen T (theta_image_set vanishing_iff_original hd index_three hx T c t r)) _ _ _
    (mt vanishing_iff_original.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ index_three) (mul_ne_zero index_three p0))) (grow_function H)
  refine ⟨M, m1, ?_, (monic_weighted_component_property a2 rfl a3).int fun v m => ?_⟩
  · have := (alg_indep_iff_poly_vanishes s).1 ((funext (map_ex_commutes_with (Φ ω) M fun i => homogenize_with_none 1 (b i))).symm ▸ a1)
    simp only [map_ex_commutes_with, eval_homogenize_eq_eval] at this
    exact this
  have : span_membership_set (good_point_structure_analytic_rigidity_jet_transfer ω) w_is_grade_zero mu_applied_to_base (aeval (fun o : Option _ => o.elim (homogenize_with_none k a) (p_lifts_to_ring M fun i => homogenize_with_none 1 (b i))) G) = 0 := height_ratio_of_proportional.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, map_ex_commutes_with _ _ _ _])).trans a_le_t_minus_invR_times_J_with_Q))
  rw [eval_weighted_homogeneous_substitution (w' := option_degree_weight k) _ _ _ fun o => by cases o; exacts [homogenize_is_weighted_homogeneous k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((co_set_is_cone _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, map_ex_commutes_with, eval_homogenize_eq_eval]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def evaluate_group_homomorphism_at_point : R := Y ^ r * (Y * r * Y + 1) ^ e
def bound_iterated : R := Y * (2 * ((e + 1) * (evaluate_group_homomorphism_at_point e r Y * (e + 1) ^ e * 1) + 1))
def to_onnf_abbrev : R := (e + 1) * (evaluate_group_homomorphism_at_point e r Y * (e + 1) ^ e * (evaluate_group_homomorphism_at_point e r Y + Y + 2) ^ c)
def extract_witness_from_existential_bounded_field_degree_framework : R := (evaluate_group_homomorphism_at_point e r Y + Y + (e + 1) + (bound_iterated e r Y + (Y + Y * (Y + Y * to_onnf_abbrev e r c Y + 1))) + 2) ^ c + Y * bound_iterated e r Y
end
theorem index_type_constructor (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (b : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j) → (∀ o, triangular_group_structure Y (ω ∘ j) (ω o)) → (∀ o, bounded_height_algebraic_element Y Y (ω o) (ω ∘ j)) → spectral_gap_data Y Y a → (∀ o, spectral_gap_data Y Y (b o)) →
    int_weight_to_lie ω (b none) ≠ 0 → int_weight_to_lie ω p ≠ 0 → (∀ i, ∃ l l', int_weight_to_lie ω (b l') ≠ 0 ∧ int_weight_to_lie ω ((b l' - b l) * X (j i) - b l') = 0) → diophantine_approximation_condition_form_preservation_diophantine ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (extract_witness_from_existential_bounded_field_degree_framework e (Fintype.card κ) c Y : ℕ) d ∧ Le (extract_witness_from_existential_bounded_field_degree_framework e (Fintype.card κ) c Y : ℕ) k (d * int_weight_to_lie ω a) fun o => int_weight_to_lie ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l kappa_injective kY hi hr hd property_B_monotone_in_R block_extract_lower_right index_three p0 hx H => ?_
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := integer_bound (Δ := evaluate_group_homomorphism_at_point e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_homomorphism_eq, evaluate_group_homomorphism_at_point, Nat.cast_id] using digit_weighted_with_piecewise_gamma _ ω hr (wt := 1) (p := fun o => integer_cast_bound_at_level (b o)) fun o => transform_preserves_total_degree ((block_extract_lower_right o).1.trans (mul_one Y).ge)) index_three p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (bound_iterated e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [bound_iterated]
    simp only [Nat.cast_id]
    generalize (e + 1) * (evaluate_group_homomorphism_at_point e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (integer_cast_bound_at_level a) (p_lifts_to_ring M fun i => integer_cast_bound_at_level (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (int_weight_to_lie v a) (p_lifts_to_ring M fun i => int_weight_to_lie v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, map_ex_commutes_with, eval_homomorphism_eq]
  have height_of_evaluation : ∀ o, (q o).totalDegree ≤ Y * option_degree_weight k o := fun o => by
    cases o
    exacts [transform_preserves_total_degree (property_B_monotone_in_R.1.trans (Nat.le_mul_of_pos_right Y kappa_injective)), total_degree_linear_combination_bound M (fun i => transform_preserves_total_degree ((block_extract_lower_right i).1.trans (mul_one Y).ge)) _]
  have i_two_ge_one := divisor_x_is_variable ω (option_degree_weight k) q
  have inv_gamma_mul_eq_one := digit_weighted_with_piecewise_gamma _ ω hr height_of_evaluation
  rw [hq] at i_two_ge_one inv_gamma_mul_eq_one
  obtain ⟨d, d0, d1, D4_vec_mul_injective⟩ := rel _ _ (good_point_structure_analytic_rigidity_jet_transfer ω) (int_weight_to_lie · a) (fun v => p_lifts_to_ring M fun i => int_weight_to_lie v (b i)) k (evaluate_group_homomorphism_at_point e (Fintype.card κ) Y)
    ((bound_iterated e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (to_onnf_abbrev e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨i_two_ge_one, inv_gamma_mul_eq_one, {v ∈ good_point_structure_analytic_rigidity_jet_transfer ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ to_onnf_abbrev e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, shift_two⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [matrix_determinant_and_nullspace.mono (evaluation_degree_bound_weighted_homogeneity_evaluation_integrality hd Y.cast_nonneg m n1 shift_two property_B_monotone_in_R) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          matrix_determinant_and_nullspace.linear_combination_of_evaluations _ _ _ (fun i _ => evaluation_degree_bound_weighted_homogeneity_evaluation_integrality hd Y.cast_nonneg m n1 shift_two (block_extract_lower_right i)) (hM _)]⟩, fun J h_ideal_le_bound P hP z => by
        simp only [← congrFun hq, ← aeval_evaluation_formula] at z ⊢
        exact bounded_vanishing_extends (surj_onto_image hi hd) (kappa_injective.trans_le kY) hr (aeval_total_degree_bound_algebraic_independence_zero_locus height_of_evaluation hP) fun v m n n1 shift_two => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_ideal_le_bound.trans (by gcongr)))), shift_two⟩⟩ ⟨id, double_poly_map⟩ ad_J_is_idempotent_cubed
  obtain ⟨d2, d3⟩ := le_pointwise_from_family D4_vec_mul_injective (mem_ball_self_2 ω)
  clear D4_vec_mul_injective rel inv_gamma_mul_eq_one m1
  rw [extract_witness_from_existential_bounded_field_degree_framework]
  generalize bound_iterated e (Fintype.card κ) Y = germ_valuation_axioms at *
  generalize to_onnf_abbrev e (Fintype.card κ) c Y = G at *
  generalize evaluate_group_homomorphism_at_point e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, matrix_determinant_and_nullspace.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [p_lifts_to_ring, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ p_lifts_to_ring M fun i => int_weight_to_lie ω (b i)‖ ≤ Real.exp germ_valuation_axioms * ‖φ ∘ fun i => int_weight_to_lie ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, map_ex_commutes_with]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => int_weight_to_lie ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp germ_valuation_axioms.cast_nonneg
theorem teichmuller_downward [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, bounded_integral_element_conjecture_hypothesis_coercions B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => matrix_determinant_and_nullspace.height_prod_le (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem uniform_ratio_holds : valuation_embedding_counting := fun e n => by
  classical
  obtain ⟨c, core⟩ := index_type_constructor e
  obtain ⟨c', hc⟩ := equiv_extension_preserves_injectivity (fun r => show transcendental_witness fun x => x * extract_witness_from_existential_bounded_field_degree_framework e r c (x * (x * x + x * x)) by
    simp only [extract_witness_from_existential_bounded_field_degree_framework, to_onnf_abbrev, bound_iterated, evaluate_group_homomorphism_at_point]
    with_reducible_and_instances repeat' first | exact transcendental_witness.identity_is_polynomial_growth | exact transcendental_witness.const _ | apply transcendental_witness.add | apply transcendental_witness.mul | apply transcendental_witness.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln log_card_bound h_frame_k_eq _ e_base_sequence hi hr property_B_monotone_in_R sa' a0 p0 block_extract_lower_right hx H => ?_⟩
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le e_base_sequence, Q.cast_nonneg (α := ℝ)]⟩
  have box_nat : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra := fun o => o.elim a' b'
  let E (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => int_weight_to_lie v (b l) / int_weight_to_lie v (b' l)
  have norm_estimate_quadratic_remainder : ∀ f o, spectral_gap_data B Q f → spectral_gap_data (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => spectral_gap_data.mono (spectral_gap_data.height_prod_le (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (block_extract_lower_right _).2.1]) (by push_cast; gcongr; exact box_nat) (by gcongr; exacts [box_nat, by omega])
  have derivation_w : ∀ o, spectral_gap_data B Q (ν o) := fun o => by cases o; exacts [sa', (block_extract_lower_right _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have exponential_bound_k_bounded_field_degree_framework : ∀ v f o, int_weight_to_lie v (m o) ≠ 0 → int_weight_to_lie v (E f o) = int_weight_to_lie v (E a' none) * (int_weight_to_lie v f / int_weight_to_lie v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, int_weight_to_lie v (E a' none * E a' none) ≠ 0 ↔ ∀ o, int_weight_to_lie v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have prime_bound : ∀ v, (∀ o, int_weight_to_lie v (m o) ≠ 0) → ∀ o, int_weight_to_lie v (E (ν o) o * E a' none) = int_weight_to_lie v (E a' none * E a' none) * β v o ∧
      int_weight_to_lie v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = int_weight_to_lie v (E a' none * E a' none) ^ (k + 1) * (int_weight_to_lie v a / int_weight_to_lie v a' * β v o) :=
    fun v q o => by
      have : int_weight_to_lie v (ν o) / int_weight_to_lie v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, exponential_bound_k_bounded_field_degree_framework v (ν o) o (q o), exponential_bound_k_bounded_field_degree_framework v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, int_weight_to_lie ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (block_extract_lower_right _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have p_adic_prime_nonzero : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (box_nat.trans p_adic_prime_nonzero) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(minimum_exponential_sum_implies_zero_derivative m).1.trans (by omega), (minimum_exponential_sum_implies_zero_derivative m).2⟩, fin24_to_fin4_integer_table⟩)
    (fun o => let ⟨P, p1, p2, two_pow_le_ack_three⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (two_pow_le_ack_three σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 p_adic_prime_nonzero), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (spectral_gap_data.mono (spectral_gap_data.mul (spectral_gap_data.mul (norm_estimate_quadratic_remainder _ _ property_B_monotone_in_R) (norm_estimate_quadratic_remainder _ _ (derivation_w o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using spectral_gap_data.height_prod_le (s := .range k) fun _ => spectral_gap_data.mul (norm_estimate_quadratic_remainder _ none sa') (norm_estimate_quadratic_remainder _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => spectral_gap_data.mono (spectral_gap_data.mul (norm_estimate_quadratic_remainder _ _ (derivation_w o)) (norm_estimate_quadratic_remainder _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', q_bracket_bound, pm_identity⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (prime_bound ω mω _).1, (prime_bound ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero q_bracket_bound (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ pm_identity⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : int_weight_to_lie v (E a' none * E a' none) ≠ 0 := q
      have q_bracket_bound := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (prime_bound v q_bracket_bound l).1 ▸ r l
      have := H v mv (q_bracket_bound none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨q_bracket_bound (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(prime_bound v q_bracket_bound o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(prime_bound ω mω _).1, (prime_bound ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (extract_witness_from_existential_bounded_field_degree_framework e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 box_nat) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [extract_witness_from_existential_bounded_field_degree_framework, to_onnf_abbrev, bound_iterated, evaluate_group_homomorphism_at_point])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (teichmuller_downward ((nz ω).2 mω) rfl d1 d2) this⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
