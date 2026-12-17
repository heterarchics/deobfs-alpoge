module
public import Proofs.weighted_norm_ball_embedding
public import Proofs.finsupp_weighted_embedding

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_dep : ι → ℕ} {K : Type} [Field K]

def hom_to_matroid (h : ∀ l, h_dep l ≤ dep l) (v : tree_node_tree_pullback_submodule h_dep) : tree_node_tree_pullback_submodule dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem injective_weighted_homogeneous_derivative_embedding_2 (h : ∀ l, h_dep l ≤ dep l) : Function.Injective (hom_to_matroid h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def degree_shift_add_monoid_hom (h : ∀ l, h_dep l ≤ dep l) : spanning_communicator_condition h_dep →+ spanning_communicator_condition dep :=
  up (hom_to_matroid h) fun v => p ^ (dep v.1.1 - h_dep v.1.1)

theorem injective_weighted_homogeneous_derivative_embedding_3 (h : ∀ l, h_dep l ≤ dep l) : Function.Injective (degree_shift_add_monoid_hom p h) :=
  shift_embedding_injective (injective_weighted_homogeneous_derivative_embedding_2 h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem identity_weighted_homogeneous_derivative_embedding (h : ∀ l, h_dep l ≤ dep l) (a : spanning_communicator_condition h_dep) : degree_2 p 1 (degree_shift_add_monoid_hom p h a) = degree_2 p 1 a := by
  refine finsupp_weight_up (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - h_dep l) * (p : ℝ) ^ h_dep l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [hom_to_matroid, dvd_map, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def bot_2 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : tree_node_tree_pullback_submodule dep := ⟨(l, 0), h0 l⟩

theorem up_weight_identity (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    degree_2 p 1 (up (bot_2 h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [degree_2, finsupp_weight_up (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [bot_2, dvd_map, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem update_dep_bound [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem multi_frobenius_is_additive {S : Type} [CommRing S] (i : ι → ℕ) (x y : triplet_structure p ι S) :
    triplet_structure.main_conclusion_under_induction i (x + y) = triplet_structure.main_conclusion_under_induction i x + triplet_structure.main_conclusion_under_induction i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem witt_vector_X_coeff {A : Type} [CommRing A] (v : tree_node_tree_pullback_submodule dep) :
    (teichm_ller_lift p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [teichm_ller_lift, hj]

variable {h : ∀ l, h_dep l ≤ dep l} {φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}

theorem eval_map_eq_ev (hφ : ∀ v, φ (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep) :
    ev K dep z (φ Q) = ev K h_dep (triplet_structure.main_conclusion_under_induction (fun l => dep l - h_dep l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K h_dep (triplet_structure.main_conclusion_under_induction (fun l => dep l - h_dep l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, ev_coeff, triplet_structure.main_conclusion_under_induction, WittVector.iterate_frobenius_coeff]
  rfl

theorem eval_mapped_frobenius_poly (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ev K dep (triplet_structure.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (teichm_ller_lift p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (ev K dep (teichm_ller_lift p dep K) R) :=
        (ev_commutes_with_alg_hom_graded_ideal_witt_constructions _ _ R).symm
    _ = C R := by rw [ev_of_teichmuller]; rfl

theorem frobenius_poly_monomial_expansion [CharP K p] (hφ : ∀ v, φ (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep) {s : Finset (spanning_communicator_condition h_dep)} (hs : (distance_bound_for_approximants_probabilistic_independence_bounds p h_dep K Q).support ⊆ s) :
    distance_bound_for_approximants_probabilistic_independence_bounds p dep K (φ Q) = ∑ I ∈ s, monomial (degree_shift_add_monoid_hom p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : tree_node_tree_pullback_submodule h_dep, ev K h_dep (triplet_structure.main_conclusion_under_induction (fun l => dep l - h_dep l) (teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)))
      (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1) := fun v => by
    rw [ev_coeff, triplet_structure.main_conclusion_under_induction, WittVector.iterate_frobenius_coeff,
      ← witt_vector_X_coeff (p := p) (A := main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (hom_to_matroid h v)]
    rfl
  rw [distance_bound_for_approximants_probabilistic_independence_bounds, eval_map_eq_ev hφ, multi_frobenius_is_additive, ev_add_eq_sum_D _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [up_monomial_one hu, ← eval_map_eq_ev hφ, eval_mapped_frobenius_poly, C_mul_monomial, mul_one]; rfl

theorem frobenius_commutes_divided_power [CharP K p] (hφ : ∀ v, φ (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    (I : spanning_communicator_condition h_dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep) : φ (D p K I Q) = D p K (degree_shift_add_monoid_hom p h I) (φ Q) := by
  classical
  rw [d_eq_coeff_of (degree_shift_add_monoid_hom p h I), frobenius_poly_monomial_expansion hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (injective_weighted_homogeneous_derivative_embedding_3 h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem frobenius_preserves_newton_polygon [CharP K p] (hφ : ∀ v, φ (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    {c : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep} (hR : R ∈ ideal_from_bounded_degree_elements p c Q) : φ R ∈ ideal_from_bounded_degree_elements p c (φ Q) := by
  have key : ideal_from_bounded_degree_elements p c Q ≤ (ideal_from_bounded_degree_elements p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, frobenius_commutes_divided_power hφ]
    exact D_in ((identity_weighted_homogeneous_derivative_embedding h I).trans_le hI) _
  exact key hR

theorem coeffs_in_range_implies_lift [Finite ι] (hφ : ∀ v, φ (X v) = X (hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hγ : R ∈ weight_eq_submodule p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : tree_node_tree_pullback_submodule dep, h_dep w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : tree_node_tree_pullback_submodule dep, p ^ (dep w.1.1 - h_dep w.1.1) ∣ b w) :
    ∃ Q ∈ weight_eq_submodule p h_dep K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (hom_to_matroid h) (fun v : tree_node_tree_pullback_submodule h_dep => p ^ (dep v.1.1 - h_dep v.1.1)) a = b := fun b hb =>
    up_surjective_x (injective_weighted_homogeneous_derivative_embedding_2 h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (hom_to_matroid h v)
  obtain ⟨Q, hQ, hs⟩ := up_preimage_exists hφ hpre
  exact ⟨Q, mem_gr_bner_basis_criterion.2 fun a ha => (identity_weighted_homogeneous_derivative_embedding h a).symm.trans (mem_gr_bner_basis_criterion.1 hγ _ (hs a ha)), hQ⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
