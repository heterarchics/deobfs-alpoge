module
public import Proofs.empty_module_placeholder_2
import Proofs.linear_lift_dual_basis
import Proofs.one_point_cross_product_det
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable (p : ℕ) [Fact p.Prime]
abbrev finsupp_zmod_p := ℕ →₀ ZMod p
abbrev witt_vector_height_bounds := Module.Dual (ZMod p) (finsupp_zmod_p p)
def e (n : ℕ) : finsupp_zmod_p p := Finsupp.single n 1
def dual_eval_map (n : ℕ) : witt_vector_height_bounds p := Finsupp.lapply n
theorem eventually_fixed_composition {g h : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem eventually_fixed_inverse {g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
def eventually_basis_fixing_subgroup : Subgroup (finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fixed_composition p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_fixed_inverse p
def is_nonzero_vanishing_eventually (φ : witt_vector_height_bounds p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev twist_by_subgroup_element (g : eventually_basis_fixing_subgroup p) (φ : witt_vector_height_bounds p) : witt_vector_height_bounds p := φ ∘ₗ g.1.symm.toLinearMap
def one_point_to_finsupp : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def one_point_embedding : OnePoint (ZMod p) → witt_vector_height_bounds p
  | OnePoint.infty => dual_eval_map p 0
  | (s : ZMod p) => s • dual_eval_map p 0 - dual_eval_map p 1
private theorem autoequivalence_eq_on_basis {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : finsupp_zmod_p p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem eventually_basis_fixing_subgroup.autoequivalence_eq_on_basis {g h : eventually_basis_fixing_subgroup p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (entropy_decomposition_determinant.probabilistic_independence_bounds.autoequivalence_eq_on_basis (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem coeff_map_id (n : ℕ) (v : finsupp_zmod_p p) : dual_eval_map p n v = v n := rfl
private theorem apply_probabilistic_independence_bounds (g : eventually_basis_fixing_subgroup p) (φ : witt_vector_height_bounds p) (v) : twist_by_subgroup_element g φ v = φ (g.1.symm v) := rfl
private theorem eq_iff_2 {g : eventually_basis_fixing_subgroup p} {φ ψ : witt_vector_height_bounds p} : twist_by_subgroup_element g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [apply_probabilistic_independence_bounds, ← h, LinearEquiv.apply_symm_apply]
private theorem eq_on_basis {g : eventually_basis_fixing_subgroup p} {φ ψ : witt_vector_height_bounds p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    twist_by_subgroup_element g φ = ψ :=
  eq_iff_2.2 fun v => LinearMap.congr_fun (autoequivalence_eq_on_basis (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem mul_compat_probabilistic_independence_bounds (g h : eventually_basis_fixing_subgroup p) (φ : witt_vector_height_bounds p) : twist_by_subgroup_element (g * h) φ = twist_by_subgroup_element g (twist_by_subgroup_element h φ) := rfl
private theorem eventually_zero_in (v : finsupp_zmod_p p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem basis_ne_zero_x (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem basis_eval_at_index_probabilistic_independence_bounds (i j : ℕ) : dual_eval_map p i (e p j) = if i = j then 1 else 0 := by
  rw [coeff_map_id, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem basis_vector_is_finite_support (n : ℕ) : is_nonzero_vanishing_eventually p (dual_eval_map p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [basis_eval_at_index_probabilistic_independence_bounds]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem is_nonzero_vanishing_eventually.twist_by_subgroup_element {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) (g : eventually_basis_fixing_subgroup p) : is_nonzero_vanishing_eventually p (twist_by_subgroup_element g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [apply_probabilistic_independence_bounds, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem is_nonzero_vanishing_eventually.smul {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) {c : ZMod p} (hc : c ≠ 0) : is_nonzero_vanishing_eventually p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def swap_to_seq : (Fin 2 → ZMod p) →ₗ[ZMod p] finsupp_zmod_p p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def projection_to_fin_two : finsupp_zmod_p p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![dual_eval_map p 1, dual_eval_map p 0]
private theorem inverse_projection_formula (x : Fin 2 → ZMod p) : swap_to_seq x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem projection_inverse_left (x : Fin 2 → ZMod p) : projection_to_fin_two (swap_to_seq x) = x := by
  ext i; fin_cases i <;> simp [projection_to_fin_two, inverse_projection_formula]
private theorem projection_kills_high_basis {n : ℕ} (hn : 2 ≤ n) : projection_to_fin_two (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [projection_to_fin_two, h0.symm, h1.symm]
private theorem high_basis_vanishes_on_low_support {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : dual_eval_map p n (swap_to_seq x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [inverse_projection_formula, h0, h1]
private theorem one_point_to_sequence (s : OnePoint (ZMod p)) : one_point_to_finsupp s = swap_to_seq (jacobian_product.rep s) := by
  induction s using OnePoint.rec <;> simp [one_point_to_finsupp, inverse_projection_formula]
private theorem pairing_via_projection (s : OnePoint (ZMod p)) (v : finsupp_zmod_p p) :
    one_point_embedding s v = jacobian_product.cross_product_2d_onepoint_representations_gl2_action (jacobian_product.rep s) (projection_to_fin_two v) := by
  induction s using OnePoint.rec <;> simp [one_point_embedding, jacobian_product.cross_product_2d_onepoint_representations_gl2_action, projection_to_fin_two, coeff_map_id]
private theorem pairing_nondegenerate_probabilistic_independence_bounds {s t : OnePoint (ZMod p)} : one_point_embedding s (one_point_to_finsupp t) = 0 ↔ s = t := by
  rw [pairing_via_projection, one_point_to_sequence, projection_inverse_left, jacobian_product.rep_injective_onepoint_representations_gl2_action]
private theorem one_point_has_distinct_probabilistic_independence_bounds (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem one_point_embedding_nonzero (s : OnePoint (ZMod p)) : one_point_to_finsupp s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := one_point_has_distinct_probabilistic_independence_bounds s; exact ht (pairing_nondegenerate_probabilistic_independence_bounds.1 (by rw [h, map_zero]))
theorem one_point_pairing_finite_support (s : OnePoint (ZMod p)) : is_nonzero_vanishing_eventually p (one_point_embedding s) := by
  obtain ⟨t, ht⟩ := one_point_has_distinct_probabilistic_independence_bounds s
  refine ⟨fun h => ht.symm (pairing_nondegenerate_probabilistic_independence_bounds.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [pairing_via_projection, projection_kills_high_basis hn]; simp [jacobian_product.cross_product_2d_onepoint_representations_gl2_action]
theorem bilinear_form_vanishes_iff_eq_public {s t : OnePoint (ZMod p)} : one_point_embedding s (one_point_to_finsupp t) = 0 ↔ s = t := pairing_nondegenerate_probabilistic_independence_bounds
theorem eventually_basis_fixing_subgroup.g_fixes_basis_eventually (g : eventually_basis_fixing_subgroup p) : ∀ᶠ n in atTop, twist_by_subgroup_element g (dual_eval_map p n) = dual_eval_map p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => eventually_zero_in _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn h_n_inl
  refine eq_on_basis fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [coeff_map_id, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), basis_eval_at_index_probabilistic_independence_bounds]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem eventually_basis_fixing_subgroup.dual_basis_extension_linear_equiv {n : ℕ} (v w : Fin n → finsupp_zmod_p p) (φ ψ : Fin n → witt_vector_height_bounds p)
    (hφ : ∀ i, is_nonzero_vanishing_eventually p (φ i)) (hψ : ∀ i, is_nonzero_vanishing_eventually p (ψ i))
    (h_phi_eq_sum : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_psi_orthogonality : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_psi_eq : ∀ i j, ψ i (v j) = 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ i, g.1 (v i) = w i ∧ entropy_decomposition_determinant.probabilistic_independence_bounds.twist_by_subgroup_element g (φ i) = ψ i := by
  obtain ⟨g, coeff_eval_eq, h_g_property_2, hfix⟩ := jacobian_product.dual_basis_extension_linear_equiv v w φ ψ h_phi_eq_sum h_psi_orthogonality hφw h_psi_eq
  have hmem : g ∈ eventually_basis_fixing_subgroup p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨coeff_eval_eq i, LinearMap.ext fun x => h_g_property_2 i x⟩⟩
theorem eventually_basis_fixing_subgroup.exists_extension_mod_p_pow {n : ℕ} (v : Fin n → finsupp_zmod_p p) (φ : Fin n → witt_vector_height_bounds p)
    (hφ : ∀ i, is_nonzero_vanishing_eventually p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ i : Fin n, g.1 (e p i) = v i ∧ twist_by_subgroup_element g (dual_eval_map p i) = φ i := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => eventually_zero_in (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 homogeneous_form_eval_diophantine_approximation_main_2
  have hδ : ∀ (a : ℕ) (i j : Fin n), dual_eval_map p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [basis_eval_at_index_probabilistic_independence_bounds]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have kernel_nonzero_2 : ∀ a b, a ≠ b → dual_eval_map p a (e p b) = 0 := fun a b h => by rw [basis_eval_at_index_probabilistic_independence_bounds, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := eventually_basis_fixing_subgroup.dual_basis_extension_linear_equiv (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => dual_eval_map p i) (fun i => dual_eval_map p (N + n + i)) (fun _ => basis_vector_is_finite_support _)
    (fun _ => basis_vector_is_finite_support _) (by simpa using hδ 0) (hδ _)
    (fun i j => kernel_nonzero_2 _ _ (by have := i.isLt; omega))
    (fun i j => kernel_nonzero_2 _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := eventually_basis_fixing_subgroup.dual_basis_extension_linear_equiv (fun i : Fin n => e p (N + n + i)) v
    (fun i => dual_eval_map p (N + n + i)) φ (fun _ => basis_vector_is_finite_support _) hφ (hδ _) h
    (fun i j => by rw [coeff_map_id]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [mul_compat_probabilistic_independence_bounds, (hg₁ i).2, (hg₂ i).2]
private theorem functional_eventually_zero_approximation (φ : witt_vector_height_bounds p) (N : ℕ) : ∃ ψ : witt_vector_height_bounds p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : finsupp_zmod_p p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v boolean_component_weight => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (boolean_component_weight x (by omega))
theorem dual_basis_exists_for_independent {n : ℕ} (v : Fin n → finsupp_zmod_p p) (boolean_component_weight : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → witt_vector_height_bounds p, (∀ i, is_nonzero_vanishing_eventually p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := jacobian_product.dual_basis_of_independent_family v boolean_component_weight
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => eventually_zero_in (v j))
  choose ψ hψ using fun i => functional_eventually_zero_approximation (φ i) N
  have h_matrix_identity_2 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using h_matrix_identity_2 i i, (hψ i).1⟩, h_matrix_identity_2⟩
theorem linear_independent_functionals_implies_dual_vectors {n : ℕ} (φ : Fin n → witt_vector_height_bounds p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → finsupp_zmod_p p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := jacobian_product.vectors_from_independent_dual_functionals φ hφ
theorem eventually_basis_fixing_subgroup.projective_triple_transitivity {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : eventually_basis_fixing_subgroup p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ twist_by_subgroup_element g (dual_eval_map p n) = dual_eval_map p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (one_point_to_finsupp c) = r • one_point_to_finsupp (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ twist_by_subgroup_element g (one_point_embedding c) = r • one_point_embedding (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := jacobian_product.gl_triple_transitivity_general h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := jacobian_product.existence_of_lifted_representation (K := ZMod p) (inc := swap_to_seq) (pr := projection_to_fin_two)
    projection_inverse_left
  have stabilizer_fixed_pt_6 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, projection_kills_high_basis hn]; simp
  have hmem : ρ L ∈ eventually_basis_fixing_subgroup p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, stabilizer_fixed_pt_6⟩
  obtain ⟨g, hg⟩ : ∃ g : eventually_basis_fixing_subgroup p, ∀ v, g.1 v = v + swap_to_seq (Matrix.mulVec γ.val (projection_to_fin_two v) -
      projection_to_fin_two v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, projection_to_fin_two (g.1 v) = Matrix.mulVec γ.val (projection_to_fin_two v) := fun v => by
    rw [hg, map_add, projection_inverse_left]; abel
  have det_bound_divisibility : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, projection_kills_high_basis hn]; simp
  · exact eq_iff_2.2 fun v => by rw [hg, map_add, high_basis_vanishes_on_low_support hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := jacobian_product.gl_action_rep_proportional γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero det_bound_divisibility) hr0,
      eq_iff_2.2 fun v => ?_⟩
    · show g.1 (one_point_to_finsupp c) = r • one_point_to_finsupp (γ • c)
      rw [hg, one_point_to_sequence, projection_inverse_left, hr, one_point_to_sequence, ← map_add, add_sub_cancel, map_smul]
    · have key : r * one_point_embedding (γ • c) (g.1 v) = γ.val.det * one_point_embedding c v := by
        rw [pairing_via_projection, pairing_via_projection, hpr, ← jacobian_product.det2_mul_vec_transform, hr,
          jacobian_product.det2_smul_left]
      show γ.val.det⁻¹ * r * one_point_embedding (γ • c) (g.1 v) = one_point_embedding c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ det_bound_divisibility]
theorem finsupp_dom_congr_in_group (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ eventually_basis_fixing_subgroup p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def finsupp_perm_as_gl_element (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : eventually_basis_fixing_subgroup p := ⟨_, finsupp_dom_congr_in_group σ h⟩
theorem swap_eventually_identity_probabilistic_independence_bounds_4 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def swap_as_eventually_basis_fixing_element (p : ℕ) [Fact p.Prime] (i j : ℕ) : eventually_basis_fixing_subgroup p := finsupp_perm_as_gl_element (Equiv.swap i j) (swap_eventually_identity_probabilistic_independence_bounds_4 i j)
@[simp] theorem group_element_maps_basis (σ h n) : (finsupp_perm_as_gl_element (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem group_element_maps_dual_basis (σ h n) : twist_by_subgroup_element (finsupp_perm_as_gl_element (p := p) σ h) (dual_eval_map p n) = dual_eval_map p (σ n) :=
  eq_on_basis fun m => by simp only [group_element_maps_basis, basis_eval_at_index_probabilistic_independence_bounds, σ.injective.eq_iff]
def lmap_domain_finsupp (ι : ℕ ↪ ℕ) : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := Finsupp.lmapDomain _ _ ι
def comap_domain_linear (ι : ℕ ↪ ℕ) (φ : witt_vector_height_bounds p) : witt_vector_height_bounds p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def nat_succ_embedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem nat_succ_embedding_apply (n : ℕ) : nat_succ_embedding n = n + 1 := rfl
private def lcomap_domain_embedding (ι : ℕ ↪ ℕ) : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := Finsupp.lcomapDomain ι ι.injective
private theorem lcomap_domain_apply_probabilistic_independence_bounds_3 (ι : ℕ ↪ ℕ) (v : finsupp_zmod_p p) (n : ℕ) : lcomap_domain_embedding ι v n = v (ι n) := rfl
private theorem lcomap_domain_left_inverse (ι : ℕ ↪ ℕ) (v : finsupp_zmod_p p) : lcomap_domain_embedding ι (lmap_domain_finsupp ι v) = v := by
  ext n; rw [lcomap_domain_apply_probabilistic_independence_bounds_3]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem lcomap_domain_outside_range_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : lcomap_domain_embedding ι (e p n) = 0 := by
  ext m; rw [lcomap_domain_apply_probabilistic_independence_bounds_3, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem compose_lcomap (ι : ℕ ↪ ℕ) (φ : witt_vector_height_bounds p) (v : finsupp_zmod_p p) : comap_domain_linear ι φ v = φ (lcomap_domain_embedding ι v) := rfl
private theorem outside_range_zero (ι : ℕ ↪ ℕ) (φ : witt_vector_height_bounds p) {n : ℕ} (h : n ∉ Set.range ι) : comap_domain_linear ι φ (e p n) = 0
    := by rw [compose_lcomap, lcomap_domain_outside_range_zero ι h, map_zero]
private theorem coeff_out_of_range_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : finsupp_zmod_p p) : dual_eval_map p n (lmap_domain_finsupp ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem eventually_of_embedding_covers_probabilistic_independence_bounds_3 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem embed_shift_commutes (ι : ℕ ↪ ℕ) (n) : lmap_domain_finsupp ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem shift_embedding_commute (ι : ℕ ↪ ℕ) (n) : comap_domain_linear ι (dual_eval_map p n) = dual_eval_map p (ι n) :=
  LinearMap.ext fun v => by rw [compose_lcomap, coeff_map_id, coeff_map_id, lcomap_domain_apply_probabilistic_independence_bounds_3]
@[simp] theorem restrict_embed_inverse (ι : ℕ ↪ ℕ) (φ : witt_vector_height_bounds p) (v) : comap_domain_linear ι φ (lmap_domain_finsupp ι v) = φ v := by
  rw [compose_lcomap, lcomap_domain_left_inverse]
theorem embedding_up_injective (ι : ℕ ↪ ℕ) : Function.Injective (lmap_domain_finsupp (p := p) ι) :=
  fun v w hvw => by rw [← lcomap_domain_left_inverse ι v, hvw, lcomap_domain_left_inverse]
theorem is_nonzero_vanishing_eventually.comap_domain_linear {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) (ι : ℕ ↪ ℕ) : is_nonzero_vanishing_eventually p (comap_domain_linear ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    eventually_of_embedding_covers_probabilistic_independence_bounds_3 ι ?_ fun n hn => outside_range_zero ι φ hn⟩
  · rw [← restrict_embed_inverse ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← embed_shift_commutes, restrict_embed_inverse, hn]
theorem exists_restriction_homomorphism (ι : ℕ ↪ ℕ) : ∃ ρ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, ∀ g,
    (∀ v, (ρ g).1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, h_q_pow_le_rho⟩ := jacobian_product.existence_of_lifted_representation (K := ZMod p) (inc := lmap_domain_finsupp (p := p) ι)
    (pr := lcomap_domain_embedding ι) (lcomap_domain_left_inverse ι)
  have hfix : ∀ (g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [h_q_pow_le_rho, lcomap_domain_outside_range_zero ι hn]; simp
  have bound_monotone_exponent : ∀ (g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) v, ρ₀ g (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g v) := fun g v => by
    rw [h_q_pow_le_rho, lcomap_domain_left_inverse, ← map_add, add_sub_cancel]
  have hmem : ∀ g : eventually_basis_fixing_subgroup p, ρ₀ g.1 ∈ eventually_basis_fixing_subgroup p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine eventually_of_embedding_covers_probabilistic_independence_bounds_3 ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← embed_shift_commutes, bound_monotone_exponent, hn]
  exact ⟨(ρ₀.comp (eventually_basis_fixing_subgroup p).subtype).codRestrict (eventually_basis_fixing_subgroup p) hmem,
    fun g => ⟨fun v => bound_monotone_exponent g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def reindex_hom_x (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p := (exists_restriction_homomorphism ι).choose
theorem reindex_hom_intertwines_embed (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) (v) : (reindex_hom_x p ι g).1 (lmap_domain_finsupp ι v) = lmap_domain_finsupp ι (g.1 v) :=
  ((exists_restriction_homomorphism ι).choose_spec g).1 v
theorem restriction_fixes_outside (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) {n} (h : n ∉ Set.range ι) : (reindex_hom_x p ι g).1 (e p n) = e p n
    := ((exists_restriction_homomorphism ι).choose_spec g).2 n h
theorem restriction_action_commute (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) (φ) : twist_by_subgroup_element (reindex_hom_x p ι g) (comap_domain_linear ι φ) = comap_domain_linear ι (twist_by_subgroup_element g φ)
    := by
  refine eq_on_basis fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← embed_shift_commutes, reindex_hom_intertwines_embed, restrict_embed_inverse, restrict_embed_inverse, apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply]
  · rw [restriction_fixes_outside ι g hn, outside_range_zero ι _ hn, outside_range_zero ι _ hn]
theorem restriction_fixes_outside_vector (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) {n} (h : n ∉ Set.range ι) :
    twist_by_subgroup_element (reindex_hom_x p ι g) (dual_eval_map p n) = dual_eval_map p n := by
  refine eq_on_basis fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← embed_shift_commutes, reindex_hom_intertwines_embed, coeff_out_of_range_zero ι h, coeff_out_of_range_zero ι h]
  · rw [restriction_fixes_outside ι g hm]
private theorem restriction_unique {ι : ℕ ↪ ℕ} {g h : eventually_basis_fixing_subgroup p} (h₁ : ∀ n, h.1 (e p (ι n)) = lmap_domain_finsupp ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : reindex_hom_x p ι g = h := by
  refine eventually_basis_fixing_subgroup.autoequivalence_eq_on_basis fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← embed_shift_commutes, reindex_hom_intertwines_embed]
  · rw [restriction_fixes_outside ι g hn, h₂ n hn]
theorem restriction_transvection (ι : ℕ ↪ ℕ) (i j) : reindex_hom_x p ι (swap_as_eventually_basis_fixing_element p i j) = swap_as_eventually_basis_fixing_element p (ι i) (ι j) := by
  refine restriction_unique (fun n => ?_) fun n hn => ?_
  · rw [swap_as_eventually_basis_fixing_element, swap_as_eventually_basis_fixing_element, group_element_maps_basis, group_element_maps_basis, embed_shift_commutes, ι.injective.swap_apply]
  · rw [swap_as_eventually_basis_fixing_element, group_element_maps_basis, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem not_mem_range_shift {n : ℕ} : n ∉ Set.range nat_succ_embedding ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [nat_succ_embedding_apply]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [nat_succ_embedding_apply] at hk; omega
private theorem inverse_shift_embedding {v : finsupp_zmod_p p} (h : dual_eval_map p 0 v = 0) : lmap_domain_finsupp nat_succ_embedding (lcomap_domain_embedding nat_succ_embedding v) = v := by
  ext n; rcases n with _ | k
  · show dual_eval_map p 0 (lmap_domain_finsupp nat_succ_embedding (lcomap_domain_embedding nat_succ_embedding v)) = dual_eval_map p 0 v
    rw [coeff_out_of_range_zero nat_succ_embedding (not_mem_range_shift.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective nat_succ_embedding.injective _ k
theorem exists_lift_through_embedding (g : eventually_basis_fixing_subgroup p) (h : g.1 (e p 0) = e p 0) (h' : twist_by_subgroup_element g (dual_eval_map p 0) = dual_eval_map
    p 0) :
    ∃ g', reindex_hom_x p nat_succ_embedding g' = g := by
  have hk : ∀ v, dual_eval_map p 0 (g.1 v) = dual_eval_map p 0 v := eq_iff_2.1 h'
  have hk' : ∀ v, dual_eval_map p 0 (g.1.symm v) = dual_eval_map p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range nat_succ_embedding := not_mem_range_shift.2 rfl
  have bound_monotone_exponent : ∀ v, lmap_domain_finsupp nat_succ_embedding (lcomap_domain_embedding nat_succ_embedding (g.1 (lmap_domain_finsupp nat_succ_embedding v))) = g.1 (lmap_domain_finsupp nat_succ_embedding v) := fun v =>
    inverse_shift_embedding (by rw [hk, coeff_out_of_range_zero nat_succ_embedding h0])
  have h_upper_bound_15 : ∀ v, lmap_domain_finsupp nat_succ_embedding (lcomap_domain_embedding nat_succ_embedding (g.1.symm (lmap_domain_finsupp nat_succ_embedding v))) = g.1.symm (lmap_domain_finsupp nat_succ_embedding v) := fun v =>
    inverse_shift_embedding (by rw [hk', coeff_out_of_range_zero nat_succ_embedding h0])
  let L : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p := LinearEquiv.ofLinearMap
    (lcomap_domain_embedding nat_succ_embedding ∘ₗ g.1.toLinearMap ∘ₗ lmap_domain_finsupp nat_succ_embedding) (lcomap_domain_embedding nat_succ_embedding ∘ₗ g.1.symm.toLinearMap ∘ₗ lmap_domain_finsupp nat_succ_embedding)
    (LinearMap.ext fun v => by
      simp [h_upper_bound_15, lcomap_domain_left_inverse])
    (LinearMap.ext fun v => by
      simp [bound_monotone_exponent, lcomap_domain_left_inverse])
  have hmem : L ∈ eventually_basis_fixing_subgroup p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show lcomap_domain_embedding nat_succ_embedding (g.1 (lmap_domain_finsupp nat_succ_embedding (e p n))) = e p n
    rw [embed_shift_commutes, nat_succ_embedding_apply, hn, ← nat_succ_embedding_apply, ← embed_shift_commutes, lcomap_domain_left_inverse]
  refine ⟨⟨L, hmem⟩, restriction_unique (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (nat_succ_embedding n)) = lmap_domain_finsupp nat_succ_embedding (lcomap_domain_embedding nat_succ_embedding (g.1 (lmap_domain_finsupp nat_succ_embedding (e p n)))); rw [bound_monotone_exponent, embed_shift_commutes]
  · rw [not_mem_range_shift.1 hn]; exact h
private theorem fin_perm_between_subsets (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, sigma_exists_2⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, swap_eventually_identity_probabilistic_independence_bounds_4 (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases opaque_X_property_from_group_data : i < n
      · rw [sigma_exists_2 i opaque_X_property_from_group_data]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← sigma_exists_2 i opaque_X_property_from_group_data]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem perm_range_outside_or_large {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem perm_agrees_on_finitely_supported {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : finsupp_zmod_p p}
    (boolean_component_weight : ∀ m ≥ n, v m = 0) : (finsupp_perm_as_gl_element σ hfin).1 v = lmap_domain_finsupp ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (boolean_component_weight m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, group_element_maps_basis, embed_shift_commutes, hσ m (hsupp m hm)]
theorem field_large_sieve_bound_2 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → eventually_basis_fixing_subgroup p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = lmap_domain_finsupp ι v) ∧
    (∀ φ, is_nonzero_vanishing_eventually p φ → ∀ᶠ n in atTop, twist_by_subgroup_element (c n) φ = comap_domain_linear ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindex_hom_x p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ twist_by_subgroup_element (c n) (dual_eval_map p (f n)) = dual_eval_map p m := by
  choose σ h_periodic_orbit hσ using fin_perm_between_subsets ι
  have hinv : ∀ n x, (finsupp_perm_as_gl_element (p := p) (σ n) (h_periodic_orbit n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, group_element_maps_basis, Equiv.apply_symm_apply]
  have h_integrable_15 : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_zero_in v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => perm_agrees_on_finitely_supported (h_periodic_orbit n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => eq_on_basis fun m => ?_⟩; rw [group_element_maps_basis]
    by_cases hm : m < n
    · rw [hσ n m hm, ← embed_shift_commutes, restrict_embed_inverse]
    · rcases perm_range_outside_or_large (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [outside_range_zero ι φ h, hN m (by omega)]
      · rw [h, ← embed_shift_commutes, restrict_embed_inverse, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => eventually_zero_in (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (restriction_unique (fun m => ?_) fun m hm => ?_).symm
    · show (finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n)).1 (g.1 ((finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n))⁻¹.1 (e p (ι m)))) =
        lmap_domain_finsupp ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [h_integrable_15 n m hm]; exact perm_agrees_on_finitely_supported (h_periodic_orbit n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), group_element_maps_basis, Equiv.apply_symm_apply, hN m (by omega),
            embed_shift_commutes]
    · show (finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n)).1 (g.1 ((finsupp_perm_as_gl_element (σ n) (h_periodic_orbit n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), group_element_maps_basis, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [group_element_maps_basis, Equiv.apply_symm_apply]
    · rw [group_element_maps_dual_basis, Equiv.apply_symm_apply]
def finsupp_to_character (u : finsupp_zmod_p p) : witt_vector_height_bounds p := Finsupp.linearCombination (ZMod p) u
private theorem finsupp_to_character_apply (u : finsupp_zmod_p p) (n : ℕ) : finsupp_to_character u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem finsupp_to_character_injective : Function.Injective (finsupp_to_character (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [finsupp_to_character_apply, finsupp_to_character_apply] at this
private theorem finsupp_to_character_zero : finsupp_to_character (0 : finsupp_zmod_p p) = 0 := autoequivalence_eq_on_basis fun n => by simp [finsupp_to_character_apply]
private theorem eventually_zero_is_finsupp_image {φ : witt_vector_height_bounds p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, finsupp_to_character u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), autoequivalence_eq_on_basis fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [finsupp_to_character_apply]; rfl
theorem nontrivial_character_is_finsupp_image (φ : witt_vector_height_bounds p) : ∃ u : finsupp_zmod_p p, is_nonzero_vanishing_eventually p φ → finsupp_to_character u = φ := by
  by_cases h : is_nonzero_vanishing_eventually p φ
  · obtain ⟨u, hu⟩ := eventually_zero_is_finsupp_image h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def choose_preimage_of_linear_map (φ : witt_vector_height_bounds p) : finsupp_zmod_p p := (nontrivial_character_is_finsupp_image φ).choose
theorem inverse_of_finsupp_to_character {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) : finsupp_to_character (choose_preimage_of_linear_map φ) = φ :=
  (nontrivial_character_is_finsupp_image φ).choose_spec h
theorem nonzero_finsupp_gives_nontrivial_character {u : finsupp_zmod_p p} (h : u ≠ 0) : is_nonzero_vanishing_eventually p (finsupp_to_character u) := by
  refine ⟨fun h0 => h (finsupp_to_character_injective (h0.trans finsupp_to_character_zero.symm)), ?_⟩
  exact (eventually_zero_in u).mono fun n hn => by rw [finsupp_to_character_apply, hn]
theorem choose_preimage_involutive_on_nonzero {u : finsupp_zmod_p p} (h : u ≠ 0) : choose_preimage_of_linear_map (finsupp_to_character u) = u :=
  finsupp_to_character_injective (inverse_of_finsupp_to_character (nonzero_finsupp_gives_nontrivial_character h))
theorem nontrivial_character_preimage_nonzero {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) : choose_preimage_of_linear_map φ ≠ 0 :=
  fun h0 => h.1 (by rw [← inverse_of_finsupp_to_character h, h0, finsupp_to_character_zero])
theorem finsupp_to_character_preserves_addition (u v : finsupp_zmod_p p) : finsupp_to_character (u + v) = finsupp_to_character u + finsupp_to_character v :=
  autoequivalence_eq_on_basis fun n => by
    rw [LinearMap.add_apply, finsupp_to_character_apply, finsupp_to_character_apply, finsupp_to_character_apply, Finsupp.add_apply]
theorem finsupp_to_character_smul (c : ZMod p) (u : finsupp_zmod_p p) : finsupp_to_character (c • u) = c • finsupp_to_character u :=
  autoequivalence_eq_on_basis fun n => by
    rw [LinearMap.smul_apply, finsupp_to_character_apply, finsupp_to_character_apply, Finsupp.smul_apply]
@[simp] theorem finsupp_to_character_of_basis (n) : finsupp_to_character (e p n) = dual_eval_map p n :=
  autoequivalence_eq_on_basis fun m => by rw [finsupp_to_character_apply, basis_eval_at_index_probabilistic_independence_bounds, e, Finsupp.single_apply]
private def finsupp_to_character_linear_map : finsupp_zmod_p p →ₗ[ZMod p] witt_vector_height_bounds p where
  toFun := finsupp_to_character
  map_add' := finsupp_to_character_preserves_addition
  map_smul' := finsupp_to_character_smul
theorem finsupp_to_character_symmetric (u v : finsupp_zmod_p p) : finsupp_to_character u v = finsupp_to_character v u := by
  refine LinearMap.congr_fun
    (autoequivalence_eq_on_basis (f := finsupp_to_character u) (g := LinearMap.applyₗ u ∘ₗ finsupp_to_character_linear_map) fun n => ?_) v
  rw [finsupp_to_character_apply]; show u n = finsupp_to_character (e p n) u; rw [finsupp_to_character_of_basis, coeff_map_id]
@[simp] theorem inverse_of_pairing_basis (n) : choose_preimage_of_linear_map (dual_eval_map p n) = e p n := by
  rw [← finsupp_to_character_of_basis, choose_preimage_involutive_on_nonzero (basis_ne_zero_x n)]
theorem reduction_commutes_with_embedding (ι : ℕ ↪ ℕ) (u : finsupp_zmod_p p) : finsupp_to_character (lmap_domain_finsupp ι u) = comap_domain_linear ι (finsupp_to_character u) := by
  refine autoequivalence_eq_on_basis fun m => ?_; rw [finsupp_to_character_apply]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← embed_shift_commutes, restrict_embed_inverse, finsupp_to_character_apply]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [outside_range_zero ι _ hm]; exact coeff_out_of_range_zero ι hm u
private theorem exists_linear_map_conjugating_reduction (g : eventually_basis_fixing_subgroup p) :
    ∃ T : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p, ∀ v, finsupp_to_character (T v) = twist_by_subgroup_element g (finsupp_to_character v) := by
  let T : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p :=
    Finsupp.linearCombination (ZMod p) fun n => choose_preimage_of_linear_map (twist_by_subgroup_element g (dual_eval_map p n))
  have key : finsupp_to_character_linear_map ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ finsupp_to_character_linear_map := autoequivalence_eq_on_basis fun n => by
    show finsupp_to_character (T (e p n)) = twist_by_subgroup_element g (finsupp_to_character (e p n))
    have hT : T (e p n) = choose_preimage_of_linear_map (twist_by_subgroup_element g (dual_eval_map p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, inverse_of_finsupp_to_character ((basis_vector_is_finite_support n).twist_by_subgroup_element g), finsupp_to_character_of_basis]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem exists_homomorphism_lift : ∃ τ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p, ∀ g u, twist_by_subgroup_element (τ g) (finsupp_to_character u) = finsupp_to_character (g.1 u) := by
  choose T hT using fun g : eventually_basis_fixing_subgroup p => exists_linear_map_conjugating_reduction g
  have injective_t : ∀ g v w, finsupp_to_character v = twist_by_subgroup_element g (finsupp_to_character w) → T g w = v := fun g v w h =>
    finsupp_to_character_injective ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    injective_t _ _ _ (by rw [hT, hT, mul_compat_probabilistic_independence_bounds])
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v, T 1 v = v := fun v => injective_t 1 v v (LinearMap.ext fun _ => rfl)
  let E : eventually_basis_fixing_subgroup p → (finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, house_one_le_one_house_function_and_theta_polynomials, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, house_one_le_one_house_function_and_theta_polynomials, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ eventually_basis_fixing_subgroup p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [eventually_basis_fixing_subgroup.g_fixes_basis_eventually g] with n hn
    exact injective_t _ _ _ (by rw [finsupp_to_character_of_basis, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => house_one_le_one_house_function_and_theta_polynomials v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => eq_iff_2.2 fun w => ?_⟩
  show finsupp_to_character (g.1 u) (T g w) = finsupp_to_character u w
  rw [finsupp_to_character_symmetric, hT, apply_probabilistic_independence_bounds, LinearEquiv.symm_apply_apply, finsupp_to_character_symmetric]
def delta_i (p : ℕ) [Fact p.Prime] : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p := exists_homomorphism_lift.choose
theorem explicit_lift_action_on_reduction (g : eventually_basis_fixing_subgroup p) (u) : twist_by_subgroup_element (delta_i p g) (finsupp_to_character u) = finsupp_to_character (g.1 u) :=
  exists_homomorphism_lift.choose_spec g u
private theorem explicit_lift_reverses (g : eventually_basis_fixing_subgroup p) (v) : finsupp_to_character ((delta_i p g).1 v) = twist_by_subgroup_element g (finsupp_to_character v) := by
  refine LinearMap.ext fun w => ?_; have := eq_iff_2.1 (explicit_lift_action_on_reduction g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [finsupp_to_character_symmetric, this, finsupp_to_character_symmetric, apply_probabilistic_independence_bounds]
private theorem eq_toReal {g h : eventually_basis_fixing_subgroup p} (H : ∀ n, twist_by_subgroup_element g (dual_eval_map p n) = finsupp_to_character (h.1 (e p n))) : delta_i p
    g = h := by
  refine eventually_basis_fixing_subgroup.autoequivalence_eq_on_basis fun n => finsupp_to_character_injective ?_; rw [explicit_lift_reverses, finsupp_to_character_of_basis, H]
theorem galois_action_involutive (g : eventually_basis_fixing_subgroup p) : delta_i p (delta_i p g) = g := eq_toReal fun n => by rw [← finsupp_to_character_of_basis, explicit_lift_action_on_reduction]
theorem galois_action_compat_phi (g : eventually_basis_fixing_subgroup p) {φ} (h : is_nonzero_vanishing_eventually p φ) : (delta_i p g).1 (choose_preimage_of_linear_map φ) = choose_preimage_of_linear_map (twist_by_subgroup_element g φ) :=
  finsupp_to_character_injective (by rw [explicit_lift_reverses, inverse_of_finsupp_to_character h, inverse_of_finsupp_to_character (h.twist_by_subgroup_element g)])
theorem explicit_lift_commutes_with_embedding (ι : ℕ ↪ ℕ) (g : eventually_basis_fixing_subgroup p) : delta_i p (reindex_hom_x p ι g) = reindex_hom_x p ι (delta_i p g) := by
  refine eq_toReal fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← shift_embedding_commute, restriction_action_commute, ← embed_shift_commutes, reindex_hom_intertwines_embed, reduction_commutes_with_embedding, explicit_lift_reverses, finsupp_to_character_of_basis]
  · rw [restriction_fixes_outside_vector ι g hn, restriction_fixes_outside ι _ hn, finsupp_to_character_of_basis]
end entropy_decomposition_determinant.probabilistic_independence_bounds
