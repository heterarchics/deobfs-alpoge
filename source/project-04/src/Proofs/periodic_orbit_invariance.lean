import Proofs.normalized_log_height
import Proofs.homogeneous_ideal_powers
import Proofs.finite_place_norm_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}
open E291425 (dual_algebraic_closure_Q)

def matroid_structure_entropy_decomposition_determinant_2 (f : injective_polynomial_tuple K N e) : Set (finsupp_zmod_p K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.base_tag_true^[n] x = c • f.base_tag_true^[m] x}
section
variable {f : injective_polynomial_tuple K N e}
theorem iterate_preserves_periodic_set (n : ℕ) : ∀ x ∈ matroid_structure_entropy_decomposition_determinant_2 f, (f.cross_level n).base_tag_true x ∈ matroid_structure_entropy_decomposition_determinant_2 f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨injective_polynomial_tuple.eval_map_nonzero _ a, i, j, c ^ e ^ n, b, by
    rw [injective_polynomial_tuple.iterate_morphism_eval, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← injective_polynomial_tuple.iterate_morphism_eval, injective_polynomial_tuple.eval_pair_smul, injective_polynomial_tuple.iterate_morphism_eval]⟩
theorem iterate_invariance_of_periodic_set (n : ℕ) : (f.cross_level n).adjugate_height_bound (matroid_structure_entropy_decomposition_determinant_2 f) (matroid_structure_entropy_decomposition_determinant_2 f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact iterate_preserves_periodic_set n x a⟩
theorem f_invariance_of_periodic_set : f.adjugate_height_bound (matroid_structure_entropy_decomposition_determinant_2 f) (matroid_structure_entropy_decomposition_determinant_2 f) := fun x a => by simpa [injective_polynomial_tuple.iterate_morphism_eval] using iterate_invariance_of_periodic_set 1 x a
theorem scalar_mul_preserves_periodic_set {c : K} (h : c ≠ 0) : ∀ x ∈ matroid_structure_entropy_decomposition_determinant_2 f, c • x ∈ matroid_structure_entropy_decomposition_determinant_2 f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← injective_polynomial_tuple.iterate_morphism_eval] at d ⊢
    rw [injective_polynomial_tuple.eval_pair_smul, injective_polynomial_tuple.eval_pair_smul, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem conjugation_transforms_periodic_set (u : GL (Fin (N + 1)) K) : matroid_structure_entropy_decomposition_determinant_2 (f.conj u u) = (u.1 *ᵥ ·) '' matroid_structure_entropy_decomposition_determinant_2 f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.conjugate_apply_x u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [matroid_structure_entropy_decomposition_determinant_2, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem exists_nonvanishing_homogeneous.linear_map_preserves_reduction {p : finsupp_zmod_p K N → Prop} (h : exists_nonvanishing_homogeneous k X p) (u : GL (Fin (N + 1)) K) :
    exists_nonvanishing_homogeneous k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (injective_polynomial_tuple.linear_map_preserves_reduction u⁻¹).bind_nonzero one_pos n, a.aeval _ (injective_polynomial_tuple.linear_map_preserves_reduction u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [injective_polynomial_tuple.eval_bind_composition_homogeneous_system_evaluation, injective_polynomial_tuple.gl_to_linear_map_apply, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem commutativity_of_bind_maps (h : f.adjugate_height_bound X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → birational_change L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : exists_nonvanishing_homogeneous k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : span_relation_weighted_sum_generators (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (spanning_set_iff_vanishing.1 ((eval_gen_monomial s).2 (g.stab_inter (o.ramsey_and (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.base_tag_true x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', eval_bind_free_lattice_evaluation, ← eval_smul_homogeneous_height_chain_conjectures (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (eval_map_ring_hom_height_chain_conjectures _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.base_tag_true x i) := fun i => by
    rw [eval_bind_free_lattice_evaluation, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, eval_smul_homogeneous_height_chain_conjectures ((f.hom i).map s'), eval_map_ring_hom_height_chain_conjectures]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.quotient_set_of_family {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : finsupp_zmod_p K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (injective_polynomial_tuple.gl_to_linear_map_apply u x ▸ (injective_polynomial_tuple.linear_map_preserves_reduction u).eval_map_nonzero x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.frame_scalar_matrix_proportionality _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem height_bound_implies_finite_type (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.base_tag_true z) + C) : main_arithmetic_geometry_results C (matroid_structure_entropy_decomposition_determinant_2 f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.base_tag_true^[n] x ≠ 0 := fun n => injective_polynomial_tuple.iterate_morphism_eval f n x ▸ injective_polynomial_tuple.eval_map_nonzero _ a
  have s : ∀ n, C < ht (f.base_tag_true^[n] x) → ht (f.base_tag_true^[n] x) < ht (f.base_tag_true^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.base_tag_true^[n] x) from height_nonneg_height_bounds_and_polynomial_evaluation _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (normalized_log_height_scalar_invariant _ fun w => z j (by rw [d, w, zero_smul]))
theorem periodic_set_is_finite_type (e2 : 2 ≤ e) : ∃ U : ℕ, main_arithmetic_geometry_results U (matroid_structure_entropy_decomposition_determinant_2 f) := by
  obtain ⟨C, h⟩ := E291425.homogeneous_map_logHeight_bounded_error f.F e f.hom f.lie_module_property
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, height_bound_implies_finite_type e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (number_field_degree_positive K).le
theorem convex_combination_toward_point (e2 : 2 ≤ e) {V : ℝ} (o : exists_nonvanishing_homogeneous k (matroid_structure_entropy_decomposition_determinant_2 f) fun x => ht x ≤ V)
    (g : span_relation_weighted_sum_generators (2 * (height_chain_conjectures.X.reduction_maps_element_into_image N e + e) + (k + e * k)) (matroid_structure_entropy_decomposition_determinant_2 f)) : main_arithmetic_geometry_results (card_le_pow_self N (height_chain_conjectures.X.reduction_maps_element_into_image N e + e) * (V + 1)) (matroid_structure_entropy_decomposition_determinant_2 f) :=
  height_bound_implies_finite_type e2 fun _ => reverse_height_bound (Y := {x ∈ matroid_structure_entropy_decomposition_determinant_2 f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := height_chain_conjectures.X.homogeneous_decomposition_in_ideal_homogeneous_ideal_membership_4 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.stab_inter (o.ramsey_and (f_invariance_of_periodic_set.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem main_implication_chain_one_height_chain_conjectures : main_implication_chain_1_height_chain_conjectures := by
  intro arch ⟨L, k, c, desc⟩ lin sigma_tendsto_at_top δ extended_derivation_on
  obtain ⟨combined_param, arch⟩ := arch 2 one_le_two
  obtain ⟨supported_by_K_only, κ, lin⟩ := lin δ extended_derivation_on
  obtain ⟨C, hC⟩ : ∃ C, C = card_le_pow_self 2 (height_chain_conjectures.X.reduction_maps_element_into_image 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, sigma_tendsto_at_top⟩ := sigma_tendsto_at_top (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, sigma_tendsto_at_top⟩ := sigma_tendsto_at_top (δ ^ t) (Nat.lt_pow_self extended_derivation_on).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + combined_param + supported_by_K_only + κ + 2 * δ ^ t + 2 * (height_chain_conjectures.X.reduction_maps_element_into_image 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * combined_param) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ span_relation_weighted_sum_generators ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (matroid_structure_entropy_decomposition_determinant_2 f₀.lift_to_injective_tuple) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), main_arithmetic_geometry_results U ((u.1 *ᵥ ·) '' matroid_structure_entropy_decomposition_determinant_2 f₀.lift_to_injective_tuple) :=
    (periodic_set_is_finite_type extended_derivation_on).imp fun U h => ⟨1, conjugation_transforms_periodic_set (f := f₀.lift_to_injective_tuple) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have extended_model : ∀ (u v : GL (Fin 3) K) (V : ℕ), main_arithmetic_geometry_results V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' matroid_structure_entropy_decomposition_determinant_2 f₀.lift_to_injective_tuple))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.linear_map_preserves_reduction u₀
  generalize Nat.find ex = U at lo extended_model
  rw [← conjugation_transforms_periodic_set] at lo extended_model g
  generalize f₀.lift_to_injective_tuple.conj u₀ u₀ = f at lo extended_model g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self extended_derivation_on _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have degree_weight_witt_verschiebung_filtration : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : injective_polynomial_tuple K 2 (δ ^ a), F.adjugate_height_bound (matroid_structure_entropy_decomposition_determinant_2 f) (matroid_structure_entropy_decomposition_determinant_2 f) := ⟨_, iterate_invariance_of_periodic_set a⟩
  have F' : ∃ F : injective_polynomial_tuple K 2 ((δ ^ a) ^ (k + 2)), F.adjugate_height_bound (matroid_structure_entropy_decomposition_determinant_2 f) (matroid_structure_entropy_decomposition_determinant_2 f) := pow_mul δ a _ ▸ ⟨_, iterate_invariance_of_periodic_set _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have tree_eval_degree_bound : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → span_relation_weighted_sum_generators n (matroid_structure_entropy_decomposition_determinant_2 f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : main_arithmetic_geometry_results (W ^ (k + 1) : ℕ) (matroid_structure_entropy_decomposition_determinant_2 f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ tree_eval_degree_bound)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le combined_param 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right tree_eval_degree_bound (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have two_pow_le_ack_three := up 4 (k + 1 + 1) (by omega)
  have pow_four_le_two_pow := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right tree_eval_degree_bound (show _ ≤ E by omega))
  obtain ⟨relation_data_fast_growing_bounds_algebraic, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => matroid_structure_entropy_decomposition_determinant_2 f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.lie_module_property⟩).resolve_left (not_not.2 (g _ ((le supported_by_K_only κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* dual_algebraic_closure_Q) × (K →+* dual_algebraic_closure_Q) // relation_data_fast_growing_bounds_algebraic p.1 p.2}, ∃ A : GL (Fin 3) dual_algebraic_closure_Q,
      exists_nonvanishing_homogeneous (W ^ k) (matroid_structure_entropy_decomposition_determinant_2 f) fun x => ∃ c : dual_algebraic_closure_Q, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, double_poly_map, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact commutativity_of_bind_maps f_invariance_of_periodic_set (by omega) _ _ double_poly_map o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, poly_f, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← injective_polynomial_tuple.gl_to_linear_map_apply]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero poly_f
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have one_le_I1 := (exists_nonvanishing_homogeneous.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := exists_gl_transform_to_frame ((g _ (by omega)).stab_inter one_le_I1)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* dual_algebraic_closure_Q) × (K →+* dual_algebraic_closure_Q) // relation_data_fast_growing_bounds_algebraic p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have three_le_two_pow_I1 : exists_nonvanishing_homogeneous (W ^ (k + 1)) (matroid_structure_entropy_decomposition_determinant_2 (f.conj u u)) fun x => ∃ (c : K) (y : finsupp_zmod_p K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (one_le_I1.linear_map_preserves_reduction u).mono le_rfl (conjugation_transforms_periodic_set u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.quotient_set_of_family _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have independent_set_extension_defect_element : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : main_arithmetic_geometry_results (325 * U) (matroid_structure_entropy_decomposition_determinant_2 (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (conjugation_transforms_periodic_set u).le y
    have := gl_action_height_bound fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).linear_map_preserves_reduction u
  replace extended_model := extended_model u
  rw [← conjugation_transforms_periodic_set] at g extended_model
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at three_le_two_pow_I1
  have generator_difference : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, poly_f, hΦ⟩ := (f'.cross_level t).main_iteration_to ι (X := {y | ∃ (c : K) (z : finsupp_zmod_p K₁ 2), (f'.cross_level t).base_tag_true (ι ∘ y) = c • ι ∘ z})
    ((eval_gen_monomial ι).1 (((g _ (by omega)).stab_inter (three_le_two_pow_I1.ramsey_and ((iterate_invariance_of_periodic_set t).pull (by positivity) three_le_two_pow_I1))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [injective_polynomial_tuple.eval_pair_smul, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : main_arithmetic_geometry_results (325 * U) {y | ι ∘ y ∈ matroid_structure_entropy_decomposition_determinant_2 f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (normalized_log_height_ring_hom_invariant ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, eta2_over_eta3_cubed⟩ := sigma_tendsto_at_top K₁ Φ _ _ _ (by
      have trivial_type_class : (0 : ℝ) < W := by exact_mod_cast tree_eval_degree_bound
      have q_bracket_bound : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have pm_identity : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have ev_negation_identity : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have four_arg_typed_product : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right q_bracket_bound (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right ev_negation_identity (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) trivial_type_class.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ matroid_structure_entropy_decomposition_determinant_2 f'
      convert scalar_mul_preserves_periodic_set poly_f _ (iterate_preserves_periodic_set t _ h) using 1
      rw [one_smul]
      exact funext fun i => (eval_map_ring_hom_height_chain_conjectures _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have one_le_Co_choice_cardinality_bounds_2 : exists_nonvanishing_homogeneous (W ^ (k + 1 + 1)) (matroid_structure_entropy_decomposition_determinant_2 (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((three_le_two_pow_I1.ramsey_and (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).linear_map_preserves_reduction (v.map ι)).mono (by omega) (conjugation_transforms_periodic_set _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [eval_smul_homogeneous_height_chain_conjectures (g1.map ι), eval_map_ring_hom_height_chain_conjectures] at z
      rw [mulVec_smul, height_eq_one_or_valuation, normalized_log_height_scalar_invariant _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), normalized_log_height_ring_hom_invariant]
      exact eta2_over_eta3_cubed y (inv_smul_smul₀ c0 (ι ∘ y) ▸ scalar_mul_preserves_periodic_set (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := convex_combination_toward_point extended_derivation_on one_le_Co_choice_cardinality_bounds_2 (conjugation_transforms_periodic_set (f := f') (v.map ι) ▸ (g _ (by omega)).linear_map_preserves_reduction _)
  rw [conjugation_transforms_periodic_set, ← hC] at this
  have := extended_model _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem main_implication_chain_two_height_chain_conjectures : main_implication_chain_2_height_chain_conjectures := by
  intro gamma_bound_to_self_bound ch sl δ extended_derivation_on
  obtain ⟨c₁, κ, gamma_bound_to_self_bound⟩ := gamma_bound_to_self_bound δ extended_derivation_on
  obtain ⟨q, c₂, ch⟩ := ch δ extended_derivation_on
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := gamma_bound_to_self_bound K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end height_chain_conjectures
