module

public import Proofs.empty_module_placeholder_2
import Proofs.linear_map_lift_dual_basis
import Proofs.one_point_gl2_representation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable (p : ℕ) [Fact p.Prime]
abbrev finsupp_zmod_p := ℕ →₀ ZMod p
abbrev monic_homogeneous_degree_condition := Module.Dual (ZMod p) (finsupp_zmod_p p)
def e (n : ℕ) : finsupp_zmod_p p := Finsupp.single n 1
def dual_eval_map (n : ℕ) : monic_homogeneous_degree_condition p := Finsupp.lapply n
theorem comp_eventually_fixes_basis {g h : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem inv_eventually_fixes_basis {g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def eventually_basis_fixing_subgroup : Subgroup (finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := comp_eventually_fixes_basis p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := inv_eventually_fixes_basis p
def is_nonzero_vanishing_eventually (φ : monic_homogeneous_degree_condition p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev finite_support_shift (g : eventually_basis_fixing_subgroup p) (φ : monic_homogeneous_degree_condition p) : monic_homogeneous_degree_condition p := φ ∘ₗ g.1.symm.toLinearMap
def one_point_to_finsupp : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def one_point_to_dual : OnePoint (ZMod p) → monic_homogeneous_degree_condition p
  | OnePoint.infty => dual_eval_map p 0
  | (s : ZMod p) => s • dual_eval_map p 0 - dual_eval_map p 1

private theorem linear_map_ext_on_basis {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : finsupp_zmod_p p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem eventually_basis_fixing_subgroup.linear_map_ext_on_basis {g h : eventually_basis_fixing_subgroup p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (entropy_decomposition_determinant.probabilistic_independence_bounds.linear_map_ext_on_basis H))

private theorem coeff_map_id (n : ℕ) (v : finsupp_zmod_p p) : dual_eval_map p n v = v n := rfl

private theorem shift_apply_probabilistic_independence_bounds (g : eventually_basis_fixing_subgroup p) (φ : monic_homogeneous_degree_condition p) (v : finsupp_zmod_p p) : finite_support_shift g φ v = φ (g.1.symm v) := rfl

private theorem shift_eq_iff {g : eventually_basis_fixing_subgroup p} {φ ψ : monic_homogeneous_degree_condition p} : finite_support_shift g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [shift_apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [shift_apply_probabilistic_independence_bounds, ← h, LinearEquiv.apply_symm_apply]

private theorem shift_eq_of_basis {g : eventually_basis_fixing_subgroup p} {φ ψ : monic_homogeneous_degree_condition p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    finite_support_shift g φ = ψ :=
  shift_eq_iff.2 (LinearMap.congr_fun (linear_map_ext_on_basis (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem shift_comp (g h : eventually_basis_fixing_subgroup p) (φ : monic_homogeneous_degree_condition p) : finite_support_shift (g * h) φ = finite_support_shift g (finite_support_shift h φ) := rfl

private theorem eventually_zero_x (v : finsupp_zmod_p p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem basis_ne_zero_x (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem dual_basis_eval_probabilistic_independence_bounds (i j : ℕ) : dual_eval_map p i (e p j) = if i = j then 1 else 0 := by
  simp [dual_eval_map, e, Finsupp.single_apply, eq_comm]
theorem dual_basis_finite_support (n : ℕ) : is_nonzero_vanishing_eventually p (dual_eval_map p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem is_nonzero_vanishing_eventually.finite_support_shift {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) (g : eventually_basis_fixing_subgroup p) : is_nonzero_vanishing_eventually p (finite_support_shift g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (shift_eq_iff.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, inv_eventually_fixes_basis p g.2] with n h₁ h₂
  rw [shift_apply_probabilistic_independence_bounds, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem is_nonzero_vanishing_eventually.smul {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) {c : ZMod p} (hc : c ≠ 0) : is_nonzero_vanishing_eventually p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def swap_to_seq : (Fin 2 → ZMod p) →ₗ[ZMod p] finsupp_zmod_p p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def seq_to_swap : finsupp_zmod_p p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![dual_eval_map p 1, dual_eval_map p 0]

private theorem swap_to_seq_apply (x : Fin 2 → ZMod p) : swap_to_seq x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem seq_swap_inverse (x : Fin 2 → ZMod p) : seq_to_swap (swap_to_seq x) = x := by
  ext i
  fin_cases i <;> simp [seq_to_swap, swap_to_seq_apply]

private theorem basis_high_index_killed {n : ℕ} (hn : 2 ≤ n) : seq_to_swap (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [seq_to_swap] <;> omega

private theorem dual_basis_high_index_killed {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : dual_eval_map p n (swap_to_seq x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [swap_to_seq_apply, h₀, h₁]

private theorem eq_action_of_basis (s : OnePoint (ZMod p)) : one_point_to_finsupp s = swap_to_seq (jacobian_chain_structure.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [swap_to_seq_apply]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [swap_to_seq_apply]

private theorem bilinear_form_eq_rep_composition (s : OnePoint (ZMod p)) (v : finsupp_zmod_p p) :
    one_point_to_dual s v = jacobian_chain_structure.max_minors_matrix (jacobian_chain_structure.rep s) (seq_to_swap v) := by
  induction s using OnePoint.rec
  · change dual_eval_map p 0 v = _
    simp [seq_to_swap, jacobian_chain_structure.max_minors_matrix]
  · rename_i s
    change (s • dual_eval_map p 0 - dual_eval_map p 1) v = _
    simp [seq_to_swap, jacobian_chain_structure.max_minors_matrix]

private theorem bilinear_form_vanishes_iff_eq_private {s t : OnePoint (ZMod p)} : one_point_to_dual s (one_point_to_finsupp t) = 0 ↔ s = t := by
  rw [bilinear_form_eq_rep_composition, eq_action_of_basis, seq_swap_inverse, jacobian_chain_structure.rep_cross_product_nondegenerate]

private theorem one_point_has_distinct_element (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem one_point_map_nonzero_probabilistic_independence_bounds (s : OnePoint (ZMod p)) : one_point_to_finsupp s ≠ 0 := by
  obtain ⟨t, ht⟩ := one_point_has_distinct_element s
  exact fun h => ht (bilinear_form_vanishes_iff_eq_private.1 (by rw [h, map_zero]))
theorem bilinear_form_is_unit (s : OnePoint (ZMod p)) : is_nonzero_vanishing_eventually p (one_point_to_dual s) := by
  obtain ⟨t, ht⟩ := one_point_has_distinct_element s
  refine ⟨fun h => ht (bilinear_form_vanishes_iff_eq_private.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [bilinear_form_eq_rep_composition, basis_high_index_killed hn, jacobian_chain_structure.max_minors_matrix]
theorem bilinear_form_vanishes_iff_eq_public {s t : OnePoint (ZMod p)} : one_point_to_dual s (one_point_to_finsupp t) = 0 ↔ s = t := bilinear_form_vanishes_iff_eq_private
theorem eventually_basis_fixing_subgroup.gl_eventually_fixes_basis (g : eventually_basis_fixing_subgroup p) : ∀ᶠ n in atTop, finite_support_shift g (dual_eval_map p n) = dual_eval_map p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eventually_zero_x _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_n_inl
  refine shift_eq_of_basis fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [coeff_map_id, hn i (Finset.mem_range.2 hi), dual_basis_eval_probabilistic_independence_bounds, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem eventually_basis_fixing_subgroup.gl_exists_extending_dual_pair {n : ℕ} (v w : Fin n → finsupp_zmod_p p) (φ ψ : Fin n → monic_homogeneous_degree_condition p)
    (hφ : ∀ i, is_nonzero_vanishing_eventually p (φ i)) (hψ : ∀ i, is_nonzero_vanishing_eventually p (ψ i))
    (h_phi_eq_sum : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_psi_orthogonality : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_psi_eq : ∀ i j, ψ i (v j) = 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ i, g.1 (v i) = w i ∧ entropy_decomposition_determinant.probabilistic_independence_bounds.finite_support_shift g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := jacobian_chain_structure.gl_exists_extending_dual_pair v w φ ψ h_phi_eq_sum h_psi_orthogonality hφw h_psi_eq
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem eventually_basis_fixing_subgroup.chain_factorization {n : ℕ} (v : Fin n → finsupp_zmod_p p) (φ : Fin n → monic_homogeneous_degree_condition p) (hφ : ∀ i, is_nonzero_vanishing_eventually p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ i : Fin n, g.1 (e p i) = v i ∧ finite_support_shift g (dual_eval_map p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eventually_zero_x (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have h_integrable_3 : ∀ i j : Fin n, dual_eval_map p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := eventually_basis_fixing_subgroup.gl_exists_extending_dual_pair (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => dual_eval_map p i) (fun i => dual_eval_map p (N + i)) (fun i => dual_basis_finite_support _) (fun i => dual_basis_finite_support _)
    (fun i j => by simp [Fin.ext_iff]) h_integrable_3
    (fun i j => by rw [dual_basis_eval_probabilistic_independence_bounds, ite_eq_right (by omega)]) (fun i j => by rw [dual_basis_eval_probabilistic_independence_bounds, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := eventually_basis_fixing_subgroup.gl_exists_extending_dual_pair (fun i : Fin n => e p (N + i)) v (fun i => dual_eval_map p (N + i)) φ
    (fun i => dual_basis_finite_support _) hφ h_integrable_3 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [shift_comp, (hg₁ i).2, (hg₂ i).2]

private theorem functional_approximation_by_compact_support (φ : monic_homogeneous_degree_condition p) (N : ℕ) : ∃ ψ : monic_homogeneous_degree_condition p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : finsupp_zmod_p p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v boolean_component_weight => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := linear_map_ext_on_basis fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (boolean_component_weight n h)), ← hφ]

theorem linear_independent_implies_dual_functionals {n : ℕ} (v : Fin n → finsupp_zmod_p p) (boolean_component_weight : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → monic_homogeneous_degree_condition p, (∀ i, is_nonzero_vanishing_eventually p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := jacobian_chain_structure.dual_basis_of_independent v boolean_component_weight
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_zero_x (v i))
  choose ψ hfin hψ using fun i => functional_approximation_by_compact_support (φ i) N
  have h_matrix_identity_2 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using h_matrix_identity_2 i i, hfin i⟩, h_matrix_identity_2⟩
theorem linear_independent_functionals_implies_dual_vectors {n : ℕ} (φ : Fin n → monic_homogeneous_degree_condition p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → finsupp_zmod_p p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := jacobian_chain_structure.primal_basis_of_independent_dual φ hφ
theorem eventually_basis_fixing_subgroup.gl_triple_existence_with_permutation {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : eventually_basis_fixing_subgroup p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ finite_support_shift g (dual_eval_map p n) = dual_eval_map p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (one_point_to_finsupp c) = r • one_point_to_finsupp (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ finite_support_shift g (one_point_to_dual c) = r • one_point_to_dual (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := jacobian_chain_structure.gl2_triple_to_triple_mapping h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := jacobian_chain_structure.existence_of_section_map (seq_swap_inverse (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + swap_to_seq (γ.val.mulVec (seq_to_swap v) - seq_to_swap v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, basis_high_index_killed hn]
  have hpr : ∀ v, seq_to_swap (ρ A v) = γ.val.mulVec (seq_to_swap v) := fun v => by
    rw [hA, map_add, seq_swap_inverse, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, shift_eq_iff.2 fun v => ?_⟩, fun c => ?_⟩
  · change dual_eval_map p n (ρ A v) = _
    rw [hA, map_add, dual_basis_high_index_killed hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := jacobian_chain_structure.gl2_onepoint_rep_scaling γ c
  have det_bound_divisibility : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr det_bound_divisibility, shift_eq_iff.2 fun v => ?_⟩
  · change ρ A (one_point_to_finsupp c) = r • one_point_to_finsupp (γ • c)
    rw [hA, eq_action_of_basis, eq_action_of_basis, seq_swap_inverse, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * one_point_to_dual (γ • c) (ρ A v) = _
    have := jacobian_chain_structure.minors_map_vector_compat γ.val (jacobian_chain_structure.rep c) (seq_to_swap v)
    rw [hγ, jacobian_chain_structure.cross_product_smul_left] at this
    rw [bilinear_form_eq_rep_composition, bilinear_form_eq_rep_composition, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ det_bound_divisibility]

theorem finsupp_dom_congr_in_gl (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ eventually_basis_fixing_subgroup p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def finsupp_perm_as_gl_element (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : eventually_basis_fixing_subgroup p := ⟨_, finsupp_dom_congr_in_gl σ h⟩
theorem swap_eventually_identity_probabilistic_independence_bounds_3 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def swap_as_eventually_basis_fixing_element (p : ℕ) [Fact p.Prime] (i j : ℕ) : eventually_basis_fixing_subgroup p := finsupp_perm_as_gl_element (Equiv.swap i j) (swap_eventually_identity_probabilistic_independence_bounds_3 i j)
@[simp] theorem perm_action_on_basis_probabilistic_independence_bounds (σ h n) : (finsupp_perm_as_gl_element (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [finsupp_perm_as_gl_element, e]
@[simp] theorem perm_action_on_coeff (σ h n) : finite_support_shift (finsupp_perm_as_gl_element (p := p) σ h) (dual_eval_map p n) = dual_eval_map p (σ n) :=
  shift_eq_of_basis fun m => by simp

def lmap_domain_finsupp (ι : ℕ ↪ ℕ) : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := Finsupp.lmapDomain _ _ ι
def comap_domain_linear (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) : monic_homogeneous_degree_condition p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def nat_succ_embedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem nat_succ_embedding_apply (n : ℕ) : nat_succ_embedding n = n + 1 := rfl
private def lcomap_domain_finsupp (ι : ℕ ↪ ℕ) : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := Finsupp.lcomapDomain ι ι.injective

private theorem lcomap_domain_apply_probabilistic_independence_bounds_2 (ι : ℕ ↪ ℕ) (v : finsupp_zmod_p p) (n : ℕ) : lcomap_domain_finsupp ι v n = v (ι n) := rfl

private theorem lcomap_lmap_roundtrip (ι : ℕ ↪ ℕ) (v : finsupp_zmod_p p) : lcomap_domain_finsupp ι (lmap_domain_finsupp ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem lcomap_of_outside_range_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : lcomap_domain_finsupp ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem comap_domain_apply_eq (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) (v : finsupp_zmod_p p) : comap_domain_linear ι φ v = φ (lcomap_domain_finsupp ι v) := rfl

private theorem comap_domain_on_outside_range_zero (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) {n : ℕ} (h : n ∉ Set.range ι) : comap_domain_linear ι φ (e p n) = 0 := by
  rw [comap_domain_apply_eq, lcomap_of_outside_range_zero ι h, map_zero]

private theorem coeff_of_lmap_outside_range_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : finsupp_zmod_p p) : dual_eval_map p n (lmap_domain_finsupp ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem eventually_of_embedding_covers_probabilistic_independence_bounds_2 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem embed_shift_commutes (ι : ℕ ↪ ℕ) (n) : lmap_domain_finsupp ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem restrict_shift_commutes (ι : ℕ ↪ ℕ) (n) : comap_domain_linear ι (dual_eval_map p n) = dual_eval_map p (ι n) :=
  LinearMap.ext fun v => lcomap_domain_apply_probabilistic_independence_bounds_2 ι v n
@[simp] theorem restrict_embed_inverse (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) (v) : comap_domain_linear ι φ (lmap_domain_finsupp ι v) = φ v := by
  rw [comap_domain_apply_eq, lcomap_lmap_roundtrip]
theorem embed_injective_probabilistic_independence_bounds (ι : ℕ ↪ ℕ) : Function.Injective (lmap_domain_finsupp (p := p) ι) :=
  Function.LeftInverse.injective (lcomap_lmap_roundtrip ι)
theorem is_nonzero_vanishing_eventually.comap_domain_linear {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) (ι : ℕ ↪ ℕ) : is_nonzero_vanishing_eventually p (comap_domain_linear ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), eventually_of_embedding_covers_probabilistic_independence_bounds_2 ι ?_ fun n hn => comap_domain_on_outside_range_zero ι φ hn⟩
  · rw [← restrict_embed_inverse ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← embed_shift_commutes, restrict_embed_inverse, hn]
theorem exists_reindex_hom (ι : ℕ ↪ ℕ) : ∃ ρ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, ∀ g,
    (∀ v, (ρ g).1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := jacobian_chain_structure.existence_of_section_map (lcomap_lmap_roundtrip (p := p) ι)
  have bound_monotone_exponent : ∀ g v, ρ g (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g v) := fun g v => by
    rw [hρ, lcomap_lmap_roundtrip, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, lcomap_of_outside_range_zero ι hn]
  have hmem : ∀ g : eventually_basis_fixing_subgroup p, ρ g.1 ∈ eventually_basis_fixing_subgroup p := fun g => by
    refine eventually_of_embedding_covers_probabilistic_independence_bounds_2 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← embed_shift_commutes, bound_monotone_exponent, hn]
  exact ⟨(ρ.comp (eventually_basis_fixing_subgroup p).subtype).codRestrict _ hmem, fun g => ⟨bound_monotone_exponent g.1, hout g.1⟩⟩
def reindex_hom_x (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p := (exists_reindex_hom ι).choose
theorem reindex_hom_intertwines_embed (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) (v) : (reindex_hom_x p ι g).1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g.1 v) :=
  ((exists_reindex_hom ι).choose_spec g).1 v
theorem reindex_hom_fixes_outside_range (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) {n} (h : n ∉ Set.range ι) : (reindex_hom_x p ι g).1 (e p n) = e p n :=
  ((exists_reindex_hom ι).choose_spec g).2 n h
theorem reindex_hom_commutes_with_action (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) (φ) : finite_support_shift (reindex_hom_x p ι g) (comap_domain_linear ι φ) = comap_domain_linear ι (finite_support_shift g φ) := by
  refine shift_eq_of_basis fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← embed_shift_commutes, reindex_hom_intertwines_embed, restrict_embed_inverse, restrict_embed_inverse, shift_apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply]
  · rw [reindex_hom_fixes_outside_range ι g h, comap_domain_on_outside_range_zero ι _ h, comap_domain_on_outside_range_zero ι _ h]
theorem reindex_hom_fixes_shift_outside_range (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) {n} (h : n ∉ Set.range ι) :
    finite_support_shift (reindex_hom_x p ι g) (dual_eval_map p n) = dual_eval_map p n := by
  refine shift_eq_of_basis fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← embed_shift_commutes, reindex_hom_intertwines_embed, coeff_of_lmap_outside_range_zero ι h, coeff_of_lmap_outside_range_zero ι h]
  · rw [reindex_hom_fixes_outside_range ι g hm]
private theorem reindex_hom_unique {ι : ℕ ↪ ℕ} {g h : eventually_basis_fixing_subgroup p} (h₁ : ∀ n, h.1 (e p (ι n)) = lmap_domain_finsupp ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : reindex_hom_x p ι g = h := by
  refine eventually_basis_fixing_subgroup.linear_map_ext_on_basis fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← embed_shift_commutes, reindex_hom_intertwines_embed]
  · rw [h₂ n hn, reindex_hom_fixes_outside_range ι g hn]
theorem reindex_hom_maps_generator (ι : ℕ ↪ ℕ) (i j) : reindex_hom_x p ι (swap_as_eventually_basis_fixing_element p i j) = swap_as_eventually_basis_fixing_element p (ι i) (ι j) := by
  refine reindex_hom_unique (fun n => ?_) fun n hn => ?_
  · rw [swap_as_eventually_basis_fixing_element, swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds, perm_action_on_basis_probabilistic_independence_bounds, embed_shift_commutes, ι.injective.swap_apply]
  · rw [swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem shift_range_characterization {n : ℕ} : n ∉ Set.range nat_succ_embedding ↔ n = 0 := by
  cases n <;> simp

private theorem embed_inverse_on_vanishing {v : finsupp_zmod_p p} (h : dual_eval_map p 0 v = 0) : lmap_domain_finsupp nat_succ_embedding (lcomap_domain_finsupp nat_succ_embedding v) = v := by
  ext n
  cases n with
  | zero => exact (coeff_of_lmap_outside_range_zero nat_succ_embedding (shift_range_characterization.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (lcomap_lmap_roundtrip nat_succ_embedding (lcomap_domain_finsupp nat_succ_embedding v)) n

theorem exists_preimage_under_shift_embedding (g : eventually_basis_fixing_subgroup p) (h : g.1 (e p 0) = e p 0) (h' : finite_support_shift g (dual_eval_map p 0) = dual_eval_map p 0) :
    ∃ g', reindex_hom_x p nat_succ_embedding g' = g := by
  have h0 : ∀ v, dual_eval_map p 0 (lmap_domain_finsupp nat_succ_embedding v) = 0 := coeff_of_lmap_outside_range_zero nat_succ_embedding (shift_range_characterization.2 rfl)
  have hg : ∀ v, lmap_domain_finsupp nat_succ_embedding (lcomap_domain_finsupp nat_succ_embedding (g.1 (lmap_domain_finsupp nat_succ_embedding v))) = g.1 (lmap_domain_finsupp nat_succ_embedding v) := fun v =>
    embed_inverse_on_vanishing ((shift_eq_iff.1 h' _).trans (h0 v))
  have hg' : ∀ v, lmap_domain_finsupp nat_succ_embedding (lcomap_domain_finsupp nat_succ_embedding (g.1.symm (lmap_domain_finsupp nat_succ_embedding v))) = g.1.symm (lmap_domain_finsupp nat_succ_embedding v) := fun v =>
    embed_inverse_on_vanishing ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p := LinearEquiv.ofLinearMap (lcomap_domain_finsupp nat_succ_embedding ∘ₗ g.1.toLinearMap ∘ₗ lmap_domain_finsupp nat_succ_embedding)
    (lcomap_domain_finsupp nat_succ_embedding ∘ₗ g.1.symm.toLinearMap ∘ₗ lmap_domain_finsupp nat_succ_embedding)
    (LinearMap.ext fun v => by simp [hg', lcomap_lmap_roundtrip]) (LinearMap.ext fun v => by simp [hg, lcomap_lmap_roundtrip])
  have hA : ∀ v, lmap_domain_finsupp nat_succ_embedding (A v) = g.1 (lmap_domain_finsupp nat_succ_embedding v) := hg
  refine ⟨⟨A, ?_⟩, reindex_hom_unique (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact embed_injective_probabilistic_independence_bounds nat_succ_embedding (by rw [hA, embed_shift_commutes, nat_succ_embedding_apply, hn])
  · rw [← embed_shift_commutes, ← hA]
  · rw [shift_range_characterization.1 hn, h]

private theorem uniform_fiber_equiv_by_perm (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, swap_eventually_identity_probabilistic_independence_bounds_3 (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem perm_image_beyond_prefix_in_embedding_range {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem coercion_agrees_on_finitely_supported_vectors {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : finsupp_zmod_p p}
    (boolean_component_weight : ∀ m ≥ n, v m = 0) : (finsupp_perm_as_gl_element σ hfin).1 v = lmap_domain_finsupp ι v := by
  have h : (finsupp_perm_as_gl_element (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    linear_map_ext_on_basis fun m => (perm_action_on_basis_probabilistic_independence_bounds σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (boolean_component_weight m hnm)

theorem exists_approximating_sequence_for_embedding (ι : ℕ ↪ ℕ) : ∃ c : ℕ → eventually_basis_fixing_subgroup p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = lmap_domain_finsupp ι v) ∧
    (∀ φ, is_nonzero_vanishing_eventually p φ → ∀ᶠ n in atTop, finite_support_shift (c n) φ = comap_domain_linear ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindex_hom_x p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ finite_support_shift (c n) (dual_eval_map p (f n)) = dual_eval_map p m := by
  choose σ hfin hσ using uniform_fiber_equiv_by_perm ι
  refine ⟨fun n => finsupp_perm_as_gl_element (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eventually_zero_x v)] with n hn
    exact coercion_agrees_on_finitely_supported_vectors (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine shift_eq_of_basis fun k => ?_
    rw [perm_action_on_basis_probabilistic_independence_bounds]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← embed_shift_commutes, restrict_embed_inverse]
    rcases perm_image_beyond_prefix_in_embedding_range (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [comap_domain_on_outside_range_zero ι φ h, hn k hk]
    · rw [h, ← embed_shift_commutes, restrict_embed_inverse, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eventually_zero_x _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_n_inl
    rw [mul_inv_eq_iff_eq_mul]
    refine eventually_basis_fixing_subgroup.linear_map_ext_on_basis fun k => ?_
    change (finsupp_perm_as_gl_element (σ n) (hfin n)).1 (g.1 (e p k)) = (reindex_hom_x p ι g).1 ((finsupp_perm_as_gl_element (σ n) (hfin n)).1 (e p k))
    rw [perm_action_on_basis_probabilistic_independence_bounds]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← embed_shift_commutes, reindex_hom_intertwines_embed]
      rcases lt_or_ge k N with transition_bound | transition_bound
      · exact coercion_agrees_on_finitely_supported_vectors (hfin n) (hσ n) (hn k (Finset.mem_range.2 transition_bound))
      · rw [hN k transition_bound, perm_action_on_basis_probabilistic_independence_bounds, embed_shift_commutes, hσ n k hk]
    rw [hN k (h_n_inl.trans hk), perm_action_on_basis_probabilistic_independence_bounds]
    rcases perm_image_beyond_prefix_in_embedding_range (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [reindex_hom_fixes_outside_range ι g h]
    · rw [h, ← embed_shift_commutes, reindex_hom_intertwines_embed, hN j (h_n_inl.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def finsupp_to_linear_map (u : finsupp_zmod_p p) : monic_homogeneous_degree_condition p := Finsupp.linearCombination (ZMod p) u

private theorem finsupp_to_linear_map_eval_basis (u : finsupp_zmod_p p) (n : ℕ) : finsupp_to_linear_map u (e p n) = u n := by simp [finsupp_to_linear_map, e]

private theorem finsupp_to_linear_map_injective : Function.Injective (finsupp_to_linear_map (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← finsupp_to_linear_map_eval_basis, h, finsupp_to_linear_map_eval_basis]

private theorem finsupp_to_linear_map_zero : finsupp_to_linear_map (0 : finsupp_zmod_p p) = 0 := linear_map_ext_on_basis fun n => finsupp_to_linear_map_eval_basis 0 n

private theorem eventually_zero_linear_map_is_finsupp_image {φ : monic_homogeneous_degree_condition p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, finsupp_to_linear_map u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, linear_map_ext_on_basis fun n => finsupp_to_linear_map_eval_basis _ n⟩

theorem exists_preimage_under_linear_map_condition (φ : monic_homogeneous_degree_condition p) : ∃ u : finsupp_zmod_p p, is_nonzero_vanishing_eventually p φ → finsupp_to_linear_map u = φ := by
  by_cases h : is_nonzero_vanishing_eventually p φ
  · exact (eventually_zero_linear_map_is_finsupp_image h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def choose_preimage_of_linear_map (φ : monic_homogeneous_degree_condition p) : finsupp_zmod_p p := (exists_preimage_under_linear_map_condition φ).choose
theorem choose_preimage_is_correct {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : finsupp_to_linear_map (choose_preimage_of_linear_map φ) = φ := (exists_preimage_under_linear_map_condition φ).choose_spec h
theorem nonzero_finsupp_maps_to_qualifying_linear_map {u : finsupp_zmod_p p} (h : u ≠ 0) : is_nonzero_vanishing_eventually p (finsupp_to_linear_map u) :=
  ⟨fun h₀ => h (finsupp_to_linear_map_injective (h₀.trans finsupp_to_linear_map_zero.symm)),
    (eventually_zero_x u).mono fun n hn => (finsupp_to_linear_map_eval_basis u n).trans hn⟩
theorem choose_preimage_involutive_on_nonzero {u : finsupp_zmod_p p} (h : u ≠ 0) : choose_preimage_of_linear_map (finsupp_to_linear_map u) = u :=
  finsupp_to_linear_map_injective (choose_preimage_is_correct (nonzero_finsupp_maps_to_qualifying_linear_map h))
theorem choose_preimage_nonzero {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : choose_preimage_of_linear_map φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← choose_preimage_is_correct h, h₀, finsupp_to_linear_map_zero])
theorem finsupp_to_linear_map_additive (u v : finsupp_zmod_p p) : finsupp_to_linear_map (u + v) = finsupp_to_linear_map u + finsupp_to_linear_map v :=
  linear_map_ext_on_basis fun n => by simp [finsupp_to_linear_map_eval_basis]
theorem pairing_smul_left_probabilistic_independence_bounds (c : ZMod p) (u : finsupp_zmod_p p) : finsupp_to_linear_map (c • u) = c • finsupp_to_linear_map u :=
  linear_map_ext_on_basis fun n => by simp [finsupp_to_linear_map_eval_basis]
@[simp] theorem pairing_basis_elem (n) : finsupp_to_linear_map (e p n) = dual_eval_map p n :=
  linear_map_ext_on_basis fun m => by rw [finsupp_to_linear_map_eval_basis, ← coeff_map_id, dual_basis_eval_probabilistic_independence_bounds, dual_basis_eval_probabilistic_independence_bounds, if_congr eq_comm rfl rfl]

private def pairing_linear_map : finsupp_zmod_p p →ₗ[ZMod p] monic_homogeneous_degree_condition p where
  toFun := finsupp_to_linear_map
  map_add' := finsupp_to_linear_map_additive
  map_smul' := pairing_smul_left_probabilistic_independence_bounds

theorem pairing_symm (u v : finsupp_zmod_p p) : finsupp_to_linear_map u v = finsupp_to_linear_map v u := by
  have h : pairing_linear_map.flip v = finsupp_to_linear_map v := linear_map_ext_on_basis fun n => by
    change finsupp_to_linear_map (e p n) v = _
    rw [pairing_basis_elem, finsupp_to_linear_map_eval_basis, coeff_map_id]
  exact LinearMap.congr_fun h u
@[simp] theorem inverse_of_pairing_basis (n) : choose_preimage_of_linear_map (dual_eval_map p n) = e p n := by
  rw [← pairing_basis_elem, choose_preimage_involutive_on_nonzero (basis_ne_zero_x n)]
theorem pairing_compat_embedding (ι : ℕ ↪ ℕ) (u : finsupp_zmod_p p) : finsupp_to_linear_map (lmap_domain_finsupp ι u) = comap_domain_linear ι (finsupp_to_linear_map u) := by
  refine linear_map_ext_on_basis fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [finsupp_to_linear_map_eval_basis, ← lcomap_domain_apply_probabilistic_independence_bounds_2, lcomap_lmap_roundtrip, ← embed_shift_commutes, restrict_embed_inverse, finsupp_to_linear_map_eval_basis]
  · rw [finsupp_to_linear_map_eval_basis, comap_domain_on_outside_range_zero ι _ h, ← coeff_map_id, coeff_of_lmap_outside_range_zero ι h]

private theorem exists_linear_map_for_galois (g : eventually_basis_fixing_subgroup p) :
    ∃ T : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p, ∀ v, finsupp_to_linear_map (T v) = finite_support_shift g (finsupp_to_linear_map v) := by
  choose t ht using fun n => eventually_zero_linear_map_is_finsupp_image ((dual_basis_finite_support (p := p) n).finite_support_shift g).2
  have h : pairing_linear_map ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ pairing_linear_map :=
    linear_map_ext_on_basis fun n => by
      change finsupp_to_linear_map (Finsupp.linearCombination (ZMod p) t (e p n)) = finite_support_shift g (finsupp_to_linear_map (e p n))
      rw [pairing_basis_elem, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem explicit_formula_main : ∃ τ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, ∀ g u, finite_support_shift (τ g) (finsupp_to_linear_map u) = finsupp_to_linear_map (g.1 u) := by
  choose T hT using exists_linear_map_for_galois (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    finsupp_to_linear_map_injective (by rw [hT, hT, hT, shift_comp])
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v, T 1 v = v := fun v => finsupp_to_linear_map_injective (hT 1 v)
  let E : eventually_basis_fixing_subgroup p → (finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact house_one_le_one_house_function_and_theta_polynomials v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact house_one_le_one_house_function_and_theta_polynomials v))
  have hmem : ∀ g, E g ∈ eventually_basis_fixing_subgroup p := fun g => by
    filter_upwards [eventually_basis_fixing_subgroup.gl_eventually_fixes_basis g] with n hn
    exact finsupp_to_linear_map_injective ((hT g _).trans (by rw [pairing_basis_elem, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => shift_eq_iff.2 fun v => ?_⟩
  change finsupp_to_linear_map (g.1 u) (T g v) = finsupp_to_linear_map u v
  rw [pairing_symm, hT, shift_apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply, pairing_symm]
def galois_action_hom (p : ℕ) [Fact p.Prime] : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p := explicit_formula_main.choose
theorem galois_action_spec (g : eventually_basis_fixing_subgroup p) (u) : finite_support_shift (galois_action_hom p g) (finsupp_to_linear_map u) = finsupp_to_linear_map (g.1 u) := explicit_formula_main.choose_spec g u

private theorem galois_action_on_pairing (g : eventually_basis_fixing_subgroup p) (v : finsupp_zmod_p p) : finsupp_to_linear_map ((galois_action_hom p g).1 v) = finite_support_shift g (finsupp_to_linear_map v) := by
  refine (shift_eq_iff.2 fun u => ?_).symm
  rw [pairing_symm, shift_eq_iff.1 (galois_action_spec g u), pairing_symm]

private theorem volume_to_real_of_finite {g h : eventually_basis_fixing_subgroup p} (H : ∀ n, finite_support_shift g (dual_eval_map p n) = finsupp_to_linear_map (h.1 (e p n))) : galois_action_hom p g = h :=
  eventually_basis_fixing_subgroup.linear_map_ext_on_basis fun n => finsupp_to_linear_map_injective (by rw [galois_action_on_pairing, pairing_basis_elem, H])

theorem galois_action_involutive (g : eventually_basis_fixing_subgroup p) : galois_action_hom p (galois_action_hom p g) = g := volume_to_real_of_finite fun n => by rw [← pairing_basis_elem, galois_action_spec]
theorem galois_action_compat_phi (g : eventually_basis_fixing_subgroup p) {φ} (h : is_nonzero_vanishing_eventually p φ) : (galois_action_hom p g).1 (choose_preimage_of_linear_map φ) = choose_preimage_of_linear_map (finite_support_shift g φ) :=
  finsupp_to_linear_map_injective (by rw [galois_action_on_pairing, choose_preimage_is_correct h, choose_preimage_is_correct (h.finite_support_shift g)])
theorem galois_action_compat_embedding (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) : galois_action_hom p (reindex_hom_x p ι g) = reindex_hom_x p ι (galois_action_hom p g) := by
  refine volume_to_real_of_finite fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← embed_shift_commutes, reindex_hom_intertwines_embed, pairing_compat_embedding, galois_action_on_pairing, pairing_basis_elem, ← reindex_hom_commutes_with_action, restrict_shift_commutes]
  · rw [reindex_hom_fixes_shift_outside_range ι g h, reindex_hom_fixes_outside_range ι _ h, pairing_basis_elem]

end entropy_decomposition_determinant.probabilistic_independence_bounds
