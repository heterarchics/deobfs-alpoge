import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.matrix_tor_preserves
import Proofs.lie_algebra_pos_def
import Proofs.lie_cone_orbit_closure
set_option autoImplicit false

namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma toR_preserves_matrix_sub (A B : real_matrix g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma toR_mem_span {𝔩 : Lie g} {A : real_matrix g ℚ} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma carrier_monotone {𝔩 coset_elem : Lie g} (h : 𝔩 ≤ coset_elem) : real_span_lie 𝔩 ≤ real_span_lie coset_elem :=
  Submodule.span_mono (Set.image_mono h)

private lemma mem_iff_anticommutator {τ : valuation_ring_structure g} {Y : real_matrix g ℝ} : Y ∈ P_monotone_decreasing τ ↔ cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := by
  simp [P_monotone_decreasing]

private lemma carrier_bracket_closure {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔞) (morphism_evaluation_at_points : Z ∈ real_span_lie 𝔟) : Y * Z - Z * Y ∈ real_span_lie 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := toR_mem_span (h a ha b hb)
      rw [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma commutator_shift {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma conjugation_anticommutation {J X : R} (left_kernel_of_one_minus_eps : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, left_kernel_of_one_minus_eps]; simp

private lemma conjugation_commutation {J X : R} (left_kernel_of_one_minus_eps : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, left_kernel_of_one_minus_eps]; simp

private lemma commutator_anticommutation {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma double_commutator_identity {J Y : R} (left_kernel_of_one_minus_eps : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, left_kernel_of_one_minus_eps, hY]; simp

end Identities

private lemma commutator_in_ideal_subalgebra {𝔩 w_lie_elem : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ)
    (hP : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie w_lie_elem) {X Y : real_matrix g ℝ} (hX : X ∈ real_span_lie 𝔩) (hY : Y ∈ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) :
    X * Y - Y * X ∈ real_span_lie w_lie_elem := by
  have left_kernel_of_one_minus_eps : cast_to_complex τ * cast_to_complex τ = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hN.1).1
  have tau_conj_in_l : cast_to_complex τ * X * cast_to_complex τ ∈ real_span_lie 𝔩 := (lie_algebra_invariant_properties_main g 𝔩 τ hN).1 X hX
  have hp : X + cast_to_complex τ * X * cast_to_complex τ ∈ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX tau_conj_in_l, mem_iff_anticommutator.mpr (conjugation_anticommutation left_kernel_of_one_minus_eps)⟩
  have hk : X - cast_to_complex τ * X * cast_to_complex τ ∈ real_span_lie 𝔩 := sub_mem hX tau_conj_in_l
  have hY' := Submodule.mem_inf.mp hY
  have h_commutator_mem : (X - cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X - cast_to_complex τ * X * cast_to_complex τ) ∈ real_span_lie w_lie_elem :=
    hP (Submodule.mem_inf.mpr ⟨((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      mem_iff_anticommutator.mpr (commutator_anticommutation (conjugation_commutation left_kernel_of_one_minus_eps) (mem_iff_anticommutator.mp hY'.2))⟩)
  have p_minus_y_bound : (X + cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X + cast_to_complex τ * X * cast_to_complex τ) ∈ real_span_lie w_lie_elem :=
    ((real_lie_algebra_axiom_main g).2.2 w_lie_elem).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X - cast_to_complex τ * X * cast_to_complex τ)) +
      ((X + cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X + cast_to_complex τ * X * cast_to_complex τ))) := by
    have e2 : ((X - cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X - cast_to_complex τ * X * cast_to_complex τ)) +
        ((X + cast_to_complex τ * X * cast_to_complex τ) * Y - Y * (X + cast_to_complex τ * X * cast_to_complex τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem h_commutator_mem p_minus_y_bound)

private lemma mem_carrier_iff_trace_q_form {𝔩 : Lie g} {T : Set (real_matrix g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : real_matrix g ℝ) :
    Y ∈ real_span_lie 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (real_matrix g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show real_span_lie 𝔩 = real_span_of_rational_set {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg real_span_of_rational_set e]
  exact (real_lie_algebra_axiom_main g).2.1 T Y

private lemma trace_commutator_identity_matrix_quadratic_form_bounds_3 {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma lie_ideal_le_normalizer_matrix_quadratic_form_bounds {𝔩 w_lie_elem : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ)
    (hP : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie w_lie_elem) (exists_orthogonal_nilpotent_element : ∀ coset_elem : Lie g, real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie coset_elem → w_lie_elem ≤ coset_elem) :
    𝔩 ≤ w_lie_elem.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ w_lie_elem → V ∈ w_lie_elem → U * V - V * U ∈ w_lie_elem := fun U V hU hV => by
    simpa [Ring.lie_def] using w_lie_elem.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ w_lie_elem ∧ A * X - X * A ∈ w_lie_elem}
      add_mem' := fun {X Y} hX hY => ⟨w_lie_elem.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact w_lie_elem.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨w_lie_elem.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨w_lie_elem.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact w_lie_elem.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨w_lie_elem.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact w_lie_elem.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((real_lie_algebra_axiom_main g).1 w_lie_elem.toSubmodule).2
  have hT₀ : ∀ X, X ∈ w_lie_elem ↔ ∀ B ∈ (T : Set (real_matrix g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (real_matrix g ℚ) := (T : Set (real_matrix g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (real_matrix g ℚ))
  have memeber_char : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ w_lie_elem ∧ A * X - X * A ∈ w_lie_elem ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, trace_commutator_identity_matrix_quadratic_form_bounds_3]
  have hle : w_lie_elem ≤ 𝔪 := exists_orthogonal_nilpotent_element 𝔪 (fun Y hY => by
    rw [mem_carrier_iff_trace_q_form memeber_char]
    have h_trace_mem := (mem_carrier_iff_trace_q_form hT₀ Y).mp (hP hY)
    have h_at_a_eq_y := (mem_carrier_iff_trace_q_form hT₀ _).mp (commutator_in_ideal_subalgebra hN hP (toR_mem_span hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨h_trace_mem, fun B hB => ?_⟩
    rw [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul, ← trace_commutator_identity_matrix_quadratic_form_bounds_3]
    exact h_at_a_eq_y B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma exists_subalgebra_normalizer_property {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) :
    ∃ w_lie_elem ≤ 𝔩, stewart_theorem_identity w_lie_elem τ ∧ shifted_set w_lie_elem τ = shifted_set 𝔩 τ ∧ 𝔩 ≤ w_lie_elem.normalizer := by
  set 𝒮 : Set (Lie g) := {coset_elem | real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie coset_elem}
  have hP : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie (sInf 𝒮) := by
    rw [(gl_secondary_theorem g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have exists_orthogonal_nilpotent_element : ∀ coset_elem : Lie g, real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie coset_elem → sInf 𝒮 ≤ coset_elem := fun coset_elem h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := exists_orthogonal_nilpotent_element 𝔩 inf_le_left
  have hnorm := lie_ideal_le_normalizer_matrix_quadratic_form_bounds hN hP exists_orthogonal_nilpotent_element
  obtain ⟨A₀, a_zero_x, hA₀⟩ := (lie_algebra_invariant_properties_main g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : compatible_tau_lie (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [commutator_shift (hA₀ _ (carrier_monotone hle (toR_mem_span hB))).1]
    refine carrier_bracket_closure (fun a ha b hb => ?_) a_zero_x (toR_mem_span hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun coset_elem h => exists_orthogonal_nilpotent_element coset_elem (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, carrier_monotone hle h.2⟩) ?_
  exact ((slice_set_lattice_properties_result g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma lie_subalgebra_ordering_matrix_quadratic_form_bounds {𝔩 coset_elem : Lie g} {τ τ' : valuation_ring_structure g} (hT : stewart_theorem_identity 𝔩 τ) (hN' : compatible_tau_lie coset_elem τ')
    (hs : shifted_set 𝔩 τ ⊆ shifted_set coset_elem τ') : 𝔩 ≤ coset_elem := by
  have hτ : τ ∈ shifted_set coset_elem τ' := hs (slice_set_lattice_properties_result g 𝔩 τ hT.1).1
  obtain ⟨big_ineq_result, hws, -⟩ := (slice_set_lattice_properties_result g coset_elem τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((slice_set_lattice_properties_result g 𝔩 τ hT.1).2.2.2.1 coset_elem big_ineq_result).1, hws]
  exact hs

private lemma mem_span_of_commutators {𝔩 : Lie g} {τ : valuation_ring_structure g} (hT : stewart_theorem_identity 𝔩 τ) (A : real_matrix g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : real_matrix g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have left_kernel_of_one_minus_eps : cast_to_complex τ * cast_to_complex τ = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hN.1).1
  obtain ⟨A₀, a_zero_x, hA₀⟩ := (lie_algebra_invariant_properties_main g 𝔩 τ hN).2.2.2.2.1
  have hP : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie 𝔡 := fun Y hY => by
    obtain ⟨mem_inf_pair, h_decomp_14⟩ := Submodule.mem_inf.mp hY
    have h_antidiag_degree := mem_iff_anticommutator.mp h_decomp_14
    have morphism_evaluation_at_points : A₀ * Y - Y * A₀ ∈ real_span_lie 𝔩 := ((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1 _ a_zero_x _ mem_inf_pair
    have hJY : cast_to_complex τ * Y - Y * cast_to_complex τ = A₀ * Y - Y * A₀ := commutator_shift (hA₀ Y mem_inf_pair).1
    have h_commutator_shift := commutator_shift (hA₀ _ morphism_evaluation_at_points).1
    rw [← hJY, double_commutator_identity left_kernel_of_one_minus_eps h_antidiag_degree] at h_commutator_shift
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← h_commutator_shift]; module
    rw [e]
    exact Submodule.smul_mem _ _ (carrier_bracket_closure hgen a_zero_x morphism_evaluation_at_points)
  exact hT.2 𝔡 hP hA

theorem lie_algebra_normalizer_main : field_descent_valuation := by
  intro g 𝔩 τ
  refine ⟨exists_subalgebra_normalizer_property, fun hT => ⟨fun τ₁ hτ₁ => ?_, mem_span_of_commutators hT, fun coset_elem τ' hN' hs =>
    lie_subalgebra_ordering_matrix_quadratic_form_bounds hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (slice_set_lattice_properties_result g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨subalgebra_normalizer, hle, hT₁, h_exists_24, -⟩ := exists_subalgebra_normalizer_property ((slice_set_lattice_properties_result g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have independent_on_Z : 𝔩 ≤ subalgebra_normalizer := lie_subalgebra_ordering_matrix_quadratic_form_bounds hT hT₁.1 (by rw [h_exists_24, hws])
  rwa [le_antisymm hle independent_on_Z] at hT₁

end matrix_quadratic_form_bounds
