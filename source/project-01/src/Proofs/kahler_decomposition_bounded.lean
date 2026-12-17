import Proofs.nondegenerate_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic
namespace E7
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def mollified_bound (N : S → ℝ) : Submodule ℂ (Module.End ℂ S) where
  carrier := {X | ∃ C, ∀ u, ‖X u‖ ≤ C * N u}
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun u => (norm_add_le _ _).trans ((add_le_add (h u) (h' u)).trans_eq (add_mul _ _ _).symm)⟩
  zero_mem' := ⟨0, fun u => by simp⟩
  smul_mem' := fun a X ⟨C, h⟩ => ⟨‖a‖ * C, fun u => (norm_smul a (X u)).trans_le
    ((mul_le_mul_of_nonneg_left (h u) (norm_nonneg a)).trans_eq (mul_assoc _ _ _).symm)⟩
theorem implies_alg_closed {G : Set (Module.End ℂ S)} (a : Module.End ℂ S) (h : ∀ X ∈ G, a * X - X * a ∈ Submodule.span ℂ G) :
    ∀ X ∈ Submodule.span ℂ G, a * X - X * a ∈ Submodule.span ℂ G :=
  Submodule.span_le (p := (Submodule.span ℂ G).comap (LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a)) |>.2 h
theorem norm_inequality_from_sum_of_squares {x y : S} {b : ℝ} (e : ‖x‖ * ‖x‖ = ‖y‖ * ‖y‖ + b * b) : ‖y‖ ≤ ‖x‖ :=
  (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ((le_add_of_nonneg_right (mul_self_nonneg b)).trans_eq e.symm)
theorem unit_graph_submodule {D D' X : Module.End ℂ S} (a : auxiliary_data_transcendence_bounded_freeness D D') (sq : D * D = 0) (h : X ∈ mollified_bound (inv_fun_decode D D')) : ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖(D + D') u‖) := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C| * 2, fun u => (h u).trans ?_⟩
  have z : ⟪D u, D' u⟫_ℂ = 0 := by rw [← a, ← Module.End.mul_apply, sq, LinearMap.zero_apply, inner_zero_left]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
  have h1 : ‖D u‖ ≤ ‖D u + D' u‖ := norm_inequality_from_sum_of_squares e
  have h2 : ‖D' u‖ ≤ ‖D u + D' u‖ := norm_inequality_from_sum_of_squares (e.trans (add_comm _ _))
  have n := norm_nonneg u
  rw [mul_assoc, LinearMap.add_apply]
  exact mul_le_mul (le_abs_self C) (by unfold inv_fun_decode; linarith) (by unfold inv_fun_decode; positivity) (abs_nonneg C)
end E7

open E7 in
theorem kahler_decomposition_via_implication_chain : entropy_admissibility → kahler_pair_anticommutation_holds_for_all_models → elliptic_regularity_estimate → kahler_decomposition_exists → existence_of_operator_pair := by
  intro la bounding_sequence ga fr n S _ _ M d F d2 hF ⟨box_power, box_scalar_multiple⟩
  have L := la n S M
  have K := bounding_sequence n S M F
  let G : Set (Module.End ℂ S) := {X | (∃ g : hermitian_complex_structure n, (∃ k ≤ d - 1, g.IsHomogeneous k) ∧ (X = M.m g ∨ X = M.m' g)) ∨ ∃ i, X = M.c i ∨ X = M.c' i}
  let Y := Submodule.span ℂ G
  have monomial_product_foundations : ∀ {g : hermitian_complex_structure n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ Y ∧ M.m' g ∈ Y := fun l h =>
    ⟨Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inl rfl⟩), Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inr rfl⟩)⟩
  have point_y_coordinate : ∀ i, M.c i ∈ Y ∧ M.c' i ∈ Y := fun i => ⟨Submodule.subset_span (.inr ⟨i, .inl rfl⟩), Submodule.subset_span (.inr ⟨i, .inr rfl⟩)⟩
  have yp : ∀ i, M.p i ∈ Y ∧ M.p' i ∈ Y := fun i => ⟨Y.smul_mem _ (Y.sub_mem (point_y_coordinate _).1 (point_y_coordinate _).2), Y.smul_mem _ (Y.sub_mem (point_y_coordinate _).2 (point_y_coordinate _).1)⟩
  have residual_vector : ∀ {a X : Module.End ℂ S}, Commute a X → a * X - X * a ∈ Y := fun h => by rw [h.eq, sub_self]; exact Y.zero_mem
  have implies_real_condition : ∀ {a X : Module.End ℂ S}, X * a - a * X ∈ Y → a * X - X * a ∈ Y := fun h => by rw [← neg_sub]; exact Y.neg_mem h
  have parameter_y_at_least_one : ∀ i j, M.c i * M.c' j - M.c' j * M.c i ∈ Y := fun i j => by
    rw [M.alg.commutation_rel]
    split_ifs
    · exact map_one M.m ▸ (monomial_product_foundations (Nat.zero_le _) (isHomogeneous_one _ _)).1
    · exact Y.zero_mem
  have cayley_transform_cayley_transform_exponential : ∀ i, ∀ X ∈ G, M.c i * X - X * M.c i ∈ Y ∧ M.c' i * X - X * M.c' i ∈ Y := by
    rintro i X (⟨g, ⟨k, l, h⟩, e⟩ | ⟨j, rfl | rfl⟩)
    · have q := fun i => monomial_product_foundations ((Nat.sub_le k 1).trans l) (h.pderiv (i := i))
      rcases i with i | i <;> rcases e with rfl | rfl
      · exact ⟨(L.cm i g).1 ▸ (q i).1, residual_vector (L.cm i g).2.2.1⟩
      · exact ⟨residual_vector (L.valuation_comap_inequality i g).2.1, implies_real_condition ((L.valuation_comap_inequality i g).2.2.2 ▸ (q i).2)⟩
      · exact ⟨residual_vector (L.cm i g).2.1, implies_real_condition ((L.cm i g).2.2.2 ▸ (q i).1)⟩
      · exact ⟨(L.valuation_comap_inequality i g).1 ▸ (q i).2, residual_vector (L.valuation_comap_inequality i g).2.2.1⟩
    · exact ⟨residual_vector (M.alg.comm i j), implies_real_condition (parameter_y_at_least_one j i)⟩
    · exact ⟨parameter_y_at_least_one i j, residual_vector (M.alg.comm' i j)⟩
  let W := mollified_bound (inv_fun_decode (M.D F) (M.D' F))
  have equiv_gamma_in_lie_algebra : ∀ {g : hermitian_complex_structure n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ W ∧ M.m' g ∈ W := fun l h =>
    ⟨box_power _ (h.totalDegree_le.trans l), (box_power _ (h.totalDegree_le.trans l)).imp fun _ q u => (L.max_normalized_valuation_ratio _ u).trans_le (q u)⟩
  have wp : ∀ i, M.p i ∈ W ∧ M.p' i ∈ W := fun i => ⟨box_scalar_multiple i, (box_scalar_multiple i).imp fun _ q u => (L.pair_norm_function _ u).trans_le (q u)⟩
  have linearized_direction_value : Y ≤ W := Submodule.span_le.2 (by
    rintro X (⟨g, ⟨k, l, h⟩, rfl | rfl⟩ | ⟨j, e⟩)
    · exact (equiv_gamma_in_lie_algebra l h).1
    · exact (equiv_gamma_in_lie_algebra l h).2
    have q := fun i => equiv_gamma_in_lie_algebra (show 1 ≤ d - 1 by omega) (isHomogeneous_X ℂ i)
    rcases j with i | i <;> rcases e with rfl | rfl
    · rw [show M.c (.inl i) = M.p i + (1 / 2 : ℂ) • M.m' (X i) by rw [L.X', cone_data_transcendence_cone_existence.p]; module]
      exact W.add_mem (wp i).1 (W.smul_mem _ (q i).2)
    · rw [show M.c' (.inl i) = M.p' i + (1 / 2 : ℂ) • M.m (X i) by rw [M.h_height_bound_25, cone_data_transcendence_cone_existence.p']; module]
      exact W.add_mem (wp i).2 (W.smul_mem _ (q i).1)
    · rw [show M.c (.inr i) = (1 / 2 : ℂ) • M.m (X i) - M.p' i by rw [M.h_height_bound_25, cone_data_transcendence_cone_existence.p']; module]
      exact W.sub_mem (W.smul_mem _ (q i).1) (wp i).2
    · rw [show M.c' (.inr i) = (1 / 2 : ℂ) • M.m' (X i) - M.p i by rw [L.X', cone_data_transcendence_cone_existence.p]; module]
      exact W.sub_mem (W.smul_mem _ (q i).2) (wp i).1)
  let H : Set (Module.End ℂ S) := {Z | ∃ E X, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) ∧ (∀ u, ‖E u‖ ≤ ‖u‖) ∧ X ∈ Y ∧ Z = E * X}
  let B := Submodule.span ℂ H
  have be : ∀ s, ∀ X ∈ Y, M.e s * X ∈ B ∧ M.e' s * X ∈ B := fun s X h =>
    ⟨Submodule.subset_span ⟨_, _, fun i => ⟨(M.aeval_tower_composition_algebra_tower_analytic_eval s i).1, (M.aeval_tower_composition_algebra_tower_analytic_eval s i).2.1⟩, fun u => (L.enorm s u).1, h, rfl⟩,
      Submodule.subset_span ⟨_, _, fun i => (M.aeval_tower_composition_algebra_tower_analytic_eval s i).2.2, fun u => (L.enorm s u).2, h, rfl⟩⟩
  have tuple_x : ∀ a, (∀ E, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) → Commute E a) → (∀ X ∈ G, a * X - X * a ∈ Y) → ∀ Z ∈ B, a * Z - Z * a ∈ B :=
    fun a h1 h2 => implies_alg_closed a (by
      rintro _ ⟨E, X, e1, e2, x, rfl⟩
      exact Submodule.subset_span ⟨E, _, e1, e2, implies_alg_closed a h2 X x, by rw [← mul_assoc, ← (h1 E e1).eq, mul_sub, mul_assoc, mul_assoc]⟩)
  have place_log_bound : B ≤ W := Submodule.span_le.2 (by
    rintro _ ⟨E, X, -, e2, x, rfl⟩
    exact (linearized_direction_value x).imp fun _ q u => (e2 _).trans (q u))
  have q := fun i => monomial_product_foundations le_rfl (hF.pderiv (i := i))
  obtain ⟨m, C, h1, h2⟩ := ga _ S M.c M.c' M.π (M.D F + M.D' F) B M.alg M.top M.main_implication_18
    (fun u v => by rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, K.adj, K.adj.symm, add_comm])
    (B.add_mem (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).1).1) (B.sum_mem fun i _ => (be _ _ (yp i).2).1))
      (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).2).2) (B.sum_mem fun i _ => (be _ _ (yp i).1).2)))
    (fun i => Submodule.subset_span ⟨1, _, fun _ => ⟨Commute.one_left _, Commute.one_left _⟩, fun _ => le_rfl, (point_y_coordinate i).1, (one_mul _).symm⟩)
    (fun Z z i => ⟨tuple_x _ (fun _ e => (e i).1) (fun X x => (cayley_transform_cayley_transform_exponential i X x).1) Z z, tuple_x _ (fun _ e => (e i).2) (fun X x => (cayley_transform_cayley_transform_exponential i X x).2) Z z⟩)
    fun Z z => unit_graph_submodule K.adj K.sq (place_log_bound z)
  exact fr S _ _ _ C K.adj K.sq (M.alg.symm m) (M.alg.idem m m le_rfl).1 (M.top.fin m) h1 h2

end derivation_frame_existence.spectral_sl2_analytic
