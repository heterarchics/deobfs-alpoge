import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.matrix_tor_preserves
import Proofs.lie_algebra_pos_def
import Proofs.slice_lie_algebra
import Proofs.lie_cone_orbit_closure
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_mem_rational_span {𝔩 : Lie g} {A : real_matrix g ℚ} (hA : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma projection_monotone {𝔩 coset_elem : Lie g} (h : 𝔩 ≤ coset_elem) : real_span_lie 𝔩 ≤ real_span_lie coset_elem :=
  Submodule.span_mono (Set.image_mono h)

private lemma projection_preserves_meet (𝔞 𝔟 : Lie g) : real_span_lie (𝔞 ⊓ 𝔟) = real_span_lie 𝔞 ⊓ real_span_lie 𝔟 := by
  have h := (gl_secondary_theorem g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma projection_of_bot_is_bot_matrix_quadratic_form_bounds : real_span_lie (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma projection_order_reflecting {𝔞 𝔟 : Lie g} (h : real_span_lie 𝔞 ≤ real_span_lie 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((real_lie_algebra_axiom_main g).2.2 𝔟).2.1 A).1 (h (toR_mem_rational_span hA))

private lemma lie_element_has_property {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔩) :
    subring_second_projection_condition Y := by
  obtain ⟨𝔰, h_secondary_thm, h_secondary⟩ := (gl_secondary_theorem g).2.1
  exact (h_secondary Y).1 (projection_monotone (fun A hA => (h_secondary_thm A).2 (h A hA)) hY)

private lemma compactness_from_proj_elements {𝔩 : Lie g} (h : ∀ Y ∈ real_span_lie 𝔩, subring_second_projection_condition Y) : anti_commuting_with_J 𝔩 := by
  obtain ⟨𝔰, h_secondary_thm, h_secondary⟩ := (gl_secondary_theorem g).2.1
  intro A hA
  exact (h_secondary_thm A).1 ((((real_lie_algebra_axiom_main g).2.2 𝔰).2.1 A).1 ((h_secondary _).2 (h _ (toR_mem_rational_span hA))))

private lemma mem_anti_self_adjoint_iff {τ : valuation_ring_structure g} {Y : real_matrix g ℝ} : Y ∈ P_monotone_decreasing τ ↔ cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := by
  simp [P_monotone_decreasing, LinearMap.mem_ker]

private lemma mem_anti_self_adjoint_iff_proj_mem {𝔥 : Lie g} {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    τ ∈ h_omega_set 𝔥 ↔ cast_to_complex τ ∈ real_span_lie 𝔥 := by
  have h := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, left_kernel_of_one_minus_eps, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, cast_to_complex τ, hc, (h _).2 rfl⟩

private lemma strong_implies_weak_anti_adj {𝔥 : Lie g} {τ : valuation_ring_structure g} (h : good_sequence_properties 𝔥 τ) : compatible_tau_lie 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((real_lie_algebra_axiom_main g).2.2 𝔥).2.2.1 _ h.2.2 _ (toR_mem_rational_span hA)⟩

private lemma normalizer_element_in_subalgebra {𝔥 : Lie g} {J Y : real_matrix g ℝ} (left_kernel_of_one_minus_eps : J ∈ real_span_lie 𝔥) (h_period_domain_exists : J * J = -1)
    (hY : Y ∈ real_span_lie 𝔥.normalizer) (h_anti_commute : J * Y + Y * J = 0) : Y ∈ real_span_lie 𝔥 := by
  have hb : ∀ Z ∈ real_span_lie 𝔥, Y * Z - Z * Y ∈ real_span_lie 𝔥 := by
    intro Z morphism_evaluation_at_points
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((gl_secondary_theorem g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left h_anti_commute
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, h_period_domain_exists]
    simp
  have hm := ((real_lie_algebra_axiom_main g).2.2 𝔥).2.2.1 J left_kernel_of_one_minus_eps _ (hb J left_kernel_of_one_minus_eps)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, h_period_domain_exists]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma strong_weak_anti_adj_membership {𝔥 : Lie g} {τ τ' : valuation_ring_structure g} (h : good_sequence_properties 𝔥 τ) (h' : compatible_tau_lie 𝔥 τ') :
    τ' ∈ h_omega_set 𝔥 := by
  obtain ⟨𝔰, h_secondary_thm, h_secondary⟩ := (gl_secondary_theorem g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (h_secondary_thm A).2 (h.2.1 A hA)⟩
  have hrs := projection_preserves_meet 𝔥.normalizer 𝔰
  have hadm : good_sequence_properties (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (h_secondary_thm A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, projection_monotone hle h.2.2⟩
  have hcx : cast_to_complex τ' ∈ real_span_lie (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((gl_secondary_theorem g).2.2.1 𝔥 _).2 h'.2.2, (h_secondary _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' hτ').2.1⟩
  have hsub : shifted_set (𝔥.normalizer ⊓ 𝔰) τ ⊆ shifted_set 𝔥 τ := by
    refine (((slice_set_lattice_properties_result g _ τ (strong_implies_weak_anti_adj hadm)).2.2.2.1 𝔥 (strong_implies_weak_anti_adj h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact normalizer_element_in_subalgebra h.2.2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).1 hY.1.1 (mem_anti_self_adjoint_iff.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (mem_anti_self_adjoint_iff_proj_mem hτ').2 (by simpa using add_mem hd h.2.2)

private lemma slice_monotone_matrix_quadratic_form_bounds {𝔩 coset_elem : Lie g} (τ : valuation_ring_structure g) (h : 𝔩 ≤ coset_elem) : ex_mem_degree_sum 𝔩 τ ≤ ex_mem_degree_sum coset_elem τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (projection_monotone h)))

private lemma slice_equality {𝔩 coset_elem : Lie g} {τ : valuation_ring_structure g} (hl : compatible_tau_lie 𝔩 τ) (hl' : compatible_tau_lie coset_elem τ)
    (hle : 𝔩 ≤ coset_elem) (h_half_dim : ex_mem_degree_sum coset_elem τ ≤ ex_mem_degree_sum 𝔩 τ) : slice coset_elem τ = slice 𝔩 τ := by
  have h7 := slice_lie_algebra_structure_instance g τ hl.1
  have hsub : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie coset_elem ⊓ P_monotone_decreasing τ := inf_le_inf_right _ (projection_monotone hle)
  have heq : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ = real_span_lie coset_elem ⊓ P_monotone_decreasing τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 coset_elem hl').2.2.2]
    have := slice_monotone_matrix_quadratic_form_bounds τ hle
    omega
  ext s
  rw [(h7.2.2.2 coset_elem hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : real_part_scaled_conjugate τ s ∈ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def sum_with_normalizer_subalgebra (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma sum_subalgebra_mem_iff {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : real_matrix g ℚ} :
    x ∈ sum_with_normalizer_subalgebra 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma projection_of_sum_subalgebra (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    real_span_lie (sum_with_normalizer_subalgebra 𝔞 𝔩 h) = real_span_lie 𝔞 ⊔ real_span_lie 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (sum_subalgebra_mem_iff.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (toR_mem_rational_span ha))
      (Submodule.mem_sup_right (toR_mem_rational_span hl))
  · exact sup_le (projection_monotone fun x hx => sum_subalgebra_mem_iff.2 (Submodule.mem_sup_left hx))
      (projection_monotone fun x hx => sum_subalgebra_mem_iff.2 (Submodule.mem_sup_right hx))

private lemma real_part_scaled_conjugate_sub_additive (τ₀ s t : valuation_ring_structure g) : real_part_scaled_conjugate τ₀ (s - t) = real_part_scaled_conjugate τ₀ s - real_part_scaled_conjugate τ₀ t := by
  ext i j
  simp [real_part_scaled_conjugate, exists_measurable, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma complex_structure_decomposition {J : real_matrix g ℝ} (h_period_domain_exists : J * J = -1) (X : real_matrix g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, h_period_domain_exists]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, h_period_domain_exists]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma slice_of_join {𝔞 𝔩 𝔥 : Lie g} {τ : valuation_ring_structure g} (ha : compatible_tau_lie 𝔞 τ) (hl : compatible_tau_lie 𝔩 τ) (hh : compatible_tau_lie 𝔥 τ)
    (hs : real_span_lie 𝔥 = real_span_lie 𝔞 ⊔ real_span_lie 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := slice_lie_algebra_structure_instance g τ hτ
  have h_period_domain_exists := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).1
  apply le_antisymm
  · intro s group_action_jet_smoothness
    rw [(h7.2.2.2 𝔥 hh).1] at group_action_jet_smoothness
    obtain ⟨hsym, hY⟩ := group_action_jet_smoothness
    have h_decomp_14 := mem_anti_self_adjoint_iff.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, h_idempotent_8, b, h_place_height_2, hab⟩ := Submodule.mem_sup.1 hY
    set P : real_matrix g ℝ → real_matrix g ℝ := fun X => (1 / 2 : ℝ) • (X + cast_to_complex τ * X * cast_to_complex τ) with hP
    have hPa : P a ∈ real_span_lie 𝔞 := Submodule.smul_mem _ _ (add_mem h_idempotent_8 ((lie_algebra_invariant_properties_main g 𝔞 τ ha).1 a h_idempotent_8))
    have hPb : P b ∈ real_span_lie 𝔩 := Submodule.smul_mem _ _ (add_mem h_place_height_2 ((lie_algebra_invariant_properties_main g 𝔩 τ hl).1 b h_place_height_2))
    have hsum : P a + P b = real_part_scaled_conjugate τ s := by
      rw [← (complex_structure_decomposition h_period_domain_exists (real_part_scaled_conjugate τ s)).2 h_decomp_14, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (mem_anti_self_adjoint_iff.2 (complex_structure_decomposition h_period_domain_exists a).1)
      (lie_element_has_property ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [real_part_scaled_conjugate_sub_additive, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s group_action_jet_smoothness
      rw [(h7.2.2.2 𝔞 ha).1] at group_action_jet_smoothness
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨group_action_jet_smoothness.1, Submodule.mem_sup_left group_action_jet_smoothness.2⟩
    · intro s group_action_jet_smoothness
      rw [(h7.2.2.2 𝔩 hl).1] at group_action_jet_smoothness
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨group_action_jet_smoothness.1, Submodule.mem_sup_right group_action_jet_smoothness.2⟩

private lemma symmetric_submodule_finrank (S : Submodule ℂ (valuation_ring_structure g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] valuation_ring_structure g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem maximal_lie_algebra_slice_properties_hold : axiom_dimension_formula := by
  intro g τ
  obtain ⟨𝔰, h_secondary_thm, h_secondary⟩ := (gl_secondary_theorem g).2.1
  have symplectic_reduction_prop : ∀ τ' ∈ symm_implies g, cast_to_complex τ' ∈ real_span_lie 𝔰 := fun τ' hτ' =>
    (h_secondary _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : valuation_ring_structure g}, good_sequence_properties 𝔥 τ → τ' ∈ h_omega_set 𝔥 → good_sequence_properties 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (mem_anti_self_adjoint_iff_proj_mem h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 h_intro_114
    have hτ : τ ∈ symm_implies g := h_intro_114.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (h_secondary_thm A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [projection_preserves_meet]
      exact ⟨(mem_anti_self_adjoint_iff_proj_mem hτ).1 h_intro_114, symplectic_reduction_prop τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [mem_anti_self_adjoint_iff_proj_mem hτ', projection_preserves_meet] at h
        exact (mem_anti_self_adjoint_iff_proj_mem hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [mem_anti_self_adjoint_iff_proj_mem hτ'] at h ⊢
        rw [projection_preserves_meet]
        exact ⟨h, symplectic_reduction_prop τ' hτ'⟩
  · intro 𝔥 h
    have hN := strong_implies_weak_anti_adj h
    have hτ := h.1
    have hmt := (gl_secondary_theorem g).2.2.2.2 τ hτ
    have hle : minimal_sub_object τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => strong_implies_weak_anti_adj (hadm h h'), strong_weak_anti_adj_membership h⟩,
      fun τ' => ⟨hadm h, fun h' => (mem_anti_self_adjoint_iff_proj_mem h'.1).2 h'.2.2⟩, slice_monotone_matrix_quadratic_form_bounds τ hle,
      fun h_half_dim => slice_equality (strong_implies_weak_anti_adj hmt.1) hN hle h_half_dim⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((mem_anti_self_adjoint_iff_proj_mem h'.1).1 h') h.2.2⟩
    · intro h'
      exact (mem_anti_self_adjoint_iff_proj_mem h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨h_result_13, h_secondary_2⟩ := (gl_secondary_theorem g).2.2.2.2 τ hτ
    have hnorm : minimal_sub_object τ ≤ 𝔩.normalizer := h_secondary_2 _ (((gl_secondary_theorem g).2.2.1 𝔩 (cast_to_complex τ)).2 hl.2.2)
    have hrs := projection_of_sum_subalgebra (minimal_sub_object τ) 𝔩 hnorm
    have h_sieve_bound_4 : good_sequence_properties (sum_with_normalizer_subalgebra (minimal_sub_object τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, compactness_from_proj_elements fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := lie_element_has_property h_result_13.2.1 ha
        have h2 := lie_element_has_property hl.2.1 hb
        unfold subring_second_projection_condition at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left h_result_13.2.2
    have hN := strong_implies_weak_anti_adj h_sieve_bound_4
    have h7 := slice_lie_algebra_structure_instance g τ hτ
    refine ⟨_, h_sieve_bound_4, fun τ' h' => ?_, projection_order_reflecting (hrs ▸ le_sup_left), ?_⟩
    · refine (mem_anti_self_adjoint_iff_proj_mem h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        cast_to_complex τ' - cast_to_complex τ ∈ real_span_lie (sum_with_normalizer_subalgebra (minimal_sub_object τ) 𝔩 hnorm)) h_sieve_bound_4.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (minimal_sub_object τ) τ) (slice 𝔩 τ)
      rw [← slice_of_join (strong_implies_weak_anti_adj h_result_13) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (strong_implies_weak_anti_adj h_result_13)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have h_filtration_bot : compatible_tau_lie ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [subring_second_projection_condition]
      · simp [toR]
    have h_good_sequence_props : good_sequence_properties 𝔰 τ := ⟨hτ, fun A hA => (h_secondary_thm A).1 hA, symplectic_reduction_prop τ hτ⟩
    refine ⟨h_filtration_bot, ?_, 𝔰, h_good_sequence_props, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [projection_of_bot_is_bot_matrix_quadratic_form_bounds, Submodule.mem_bot, sub_eq_zero] at hd
        exact (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (mem_anti_self_adjoint_iff_proj_mem h).2 (symplectic_reduction_prop τ' h)⟩
    · have h7 := slice_lie_algebra_structure_instance g τ hτ
      rw [← (h7.2.2.2 𝔰 (strong_implies_weak_anti_adj h_good_sequence_props)).2.2.1]
      refine symmetric_submodule_finrank _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (strong_implies_weak_anti_adj h_good_sequence_props)).1]
      exact ⟨And.left, fun hs => ⟨hs, (h_secondary _).2 (h7.1 s hs).1⟩⟩

end matrix_quadratic_form_bounds
