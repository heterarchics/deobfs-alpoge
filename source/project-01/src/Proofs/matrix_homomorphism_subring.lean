import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.conjugate_ring_condition
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem matrix_to_real_identity (R : Type) [Ring R] : integer_matrix_cocycle R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mem_hom_iff_commutes {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a := Iff.rfl

theorem hom_composition_transitive {L : graded_system Γ ι} {L' : graded_system Γ κ} {L'' : graded_system Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [mem_hom_iff_commutes] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem hom_maps_top_to_top {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := mem_hom_iff_commutes.2 ⟨(mem_hom_iff_commutes.1 ha).1, fun s _ => (mem_hom_iff_commutes.1 ha).2 s (Subgroup.mem_top s)⟩

def endomorphism_subring (L : graded_system Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := hom_composition_transitive (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := mem_hom_iff_commutes.2 ⟨by rw [matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem endomorphism_subring_mem_iff {L : graded_system Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ endomorphism_subring L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem monotone_in_Y_bound {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : choice_admissibility X S) (hXY : X ≤ Y) : choice_admissibility Y S := by
  unfold choice_admissibility at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem order_subring_monotone {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨monotone_in_Y_bound h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem factorial_bound_by_exponential {R n : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (hn : n ≤ R) : (n + 1).factorial ≤ approximation_growth_bounds.E 1 R :=
  approximation_growth_bounds.le_one_of_le_enum hR ((approximation_growth_bounds.Le.le_factorial (approximation_growth_bounds.Le.add (approximation_growth_bounds.Le.le_of_le_R (j := 0) hn) approximation_growth_bounds.Le.le_of_le_default)).mono)

theorem from_avg (h1 : elliptic_torsion_conjecture) (h2 : list_extension_degree_bound) (h3 : torus_shift_covering) (h4 : approximation_bound_from_weight) (h5 : fixed_field_degree_bound) (reduction_coordinate_height_dichotomy : ackermann_growth_bounds_3) : single_lattice_bound := by
  intro Γ ι _ _ _ L R X χ Δ hR hn every_mv_polynomial_is_bounded term_wrzedy
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ every_mv_polynomial_is_bounded
  have hiso : isometry_condition_complex_torus_lattice L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := term_wrzedy L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (approximation_growth_bounds.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (factorial_bound_by_exponential hR hn)
  have hS := h4 ι (approximation_growth_bounds.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (approximation_growth_bounds.T_lower_bound_via_x 1 hn)
    hc hc' hw hadj hP
  rw [(reduction_coordinate_height_dichotomy.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (endomorphism_subring L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, endomorphism_subring L₁ Δ, order_subring_monotone hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine reduction_coordinate_height_dichotomy.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold power_sum_product_bound
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact hom_composition_transitive (hom_maps_top_to_top hγ') (hom_composition_transitive (endomorphism_subring_mem_iff.1 ha) (hom_maps_top_to_top hγ))
  · have h := hom_composition_transitive (hom_maps_top_to_top hγ) (hom_composition_transitive ha (hom_maps_top_to_top hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact endomorphism_subring_mem_iff.2 h

end complex_torus_lattice.P.conjugate_ring_condition

theorem complex_torus_lattice.P.to_fin_conversion (h1 : complex_torus_lattice.elliptic_torsion_conjecture) (h2 : complex_torus_lattice.list_extension_degree_bound) (h3 : complex_torus_lattice.torus_shift_covering) (h4 : complex_torus_lattice.approximation_bound_from_weight) (h5 : complex_torus_lattice.fixed_field_degree_bound) (reduction_coordinate_height_dichotomy : complex_torus_lattice.ackermann_growth_bounds_3) : complex_torus_lattice.single_lattice_bound :=
  complex_torus_lattice.P.conjugate_ring_condition.from_avg h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
