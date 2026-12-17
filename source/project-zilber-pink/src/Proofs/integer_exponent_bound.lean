import Proofs.polydisc_slice_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.holomorphic_polydisc_bounds
open Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B : ℝ} {y : V a} {j : Fin a}
  (d : DifferentiableOn ℂ f (subspace_data_structure 900 a)) (h : ∀ y ∈ subspace_data_structure 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B)
include d h

theorem zmod_char_group_homomorphism (j : Fin a) (k : ℤ) : IsClosed {y : subspace_data_structure 900 a | shift_le_out fun t => f (update y.1 j t) * t ^ k} := by
  have e : {y : subspace_data_structure 900 a | shift_le_out fun t => f (update y.1 j t) * t ^ k} =
      ⋂ t ∈ D, {y : subspace_data_structure 900 a | ‖(∏ i ∈ {j}ᶜ, y.1 i ^ R) * (f (update y.1 j t) * t ^ k)‖ ≤ B * 850 ^ (k - R)} := by
    refine Set.ext fun y => ⟨fun b => mem_iInter₂.2 fun t i => bound_on_disc_via_max_modulus d y.2 b _ (fun t i e => ?_) i, fun b =>
      p_adics_uncountable (j := j) (R := R) (B := B * 850 ^ (k - R)) y.2 fun t i => (mem_iInter₂.1 b t i :)⟩
    rw [show t ^ k = t ^ R * t ^ (k - R) by rw [← zpow_natCast, ← zpow_add₀ (product_height i).1, add_sub_cancel], ← mul_assoc (f _), ← mul_assoc,
      norm_mul, norm_zpow, e]
    exact mul_le_mul_of_nonneg_right (mem_open_map_mul h y.2 j i) (by positivity)
  rw [e]
  exact isClosed_biInter fun t i => isClosed_le (.norm (.mul (continuous_finset_prod _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).pow R) (.mul (d.continuousOn.comp_continuous
    (continuous_subtype_val.update j continuous_const) fun y => product_update_split y.2 j (product_height i)) continuous_const))) continuous_const
theorem exists_integer_exponent_bound (z : ∀ y ∈ subspace_data_structure 900 a, f y ≠ 0) (h' : ∀ y ∈ subspace_data_structure 900 a, ‖(f y)⁻¹‖ * ∏ j, ‖y j‖ ^ R ≤ B) (j : Fin a) : ∃ k : ℤ, |k| ≤ R ∧
    ∀ y ∈ subspace_data_structure 900 a, (shift_le_out fun t => f (update y j t) * t ^ (-k)) ∧ shift_le_out fun t => (f (update y j t))⁻¹ * t ^ (- -k) := by
  let S := fun k : ℤ => {y : subspace_data_structure 900 a | (shift_le_out fun t => f (update y.1 j t) * t ^ (-k)) ∧ shift_le_out fun t => (f (update y.1 j t))⁻¹ * t ^ (- -k)}
  have z' := fun (y : subspace_data_structure 900 a) t (i : t ∈ D) => z _ (product_update_split y.2 j (product_height i))
  have o : ∀ y, ∃ k ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)), y ∈ S k := fun y => prime_exponent_existence (rescaled_function d y.2 j block_extract_lower_right) (z' y) (R + R) (-R)
    (by simpa using p_adics_uncountable (g := fun t => f (update y.1 j t) * t ^ R) y.2 fun t => mem_open_map_mul h y.2 j)
    (by simpa using p_adics_uncountable (g := fun t => (f (update y.1 j t))⁻¹ * t ^ R) y.2 fun t => mem_open_map_mul (f := fun y => (f y)⁻¹) h' y.2 j)
  have c : ∀ k, IsClosed (S k) := fun k => (zmod_char_group_homomorphism d h j (-k)).inter (zmod_char_group_homomorphism (f := fun y => (f y)⁻¹) (d.inv z) h' j (- -k))
  obtain ⟨k, l, b⟩ := o ⟨1, fun _ => by simp⟩
  have e : (S k)ᶜ = ⋃ i ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)) \ {k}, S i := Set.ext fun y => ⟨fun n =>
    let ⟨i, m, e⟩ := o y
    mem_iUnion₂.2 ⟨i, ⟨m, fun c => n ((congrArg S c).le e)⟩, e⟩, fun i n =>
    let ⟨_, m, e⟩ := mem_iUnion₂.1 i
    m.2 ((laurent_exponent_ordering (z' y) e.1 n.2).antisymm (laurent_exponent_ordering (z' y) n.1 e.2))⟩
  have u : S k = univ := IsClopen.eq_univ ⟨c k, isClosed_compl_iff.1 (by
    rw [e]; exact Finite.isClosed_biUnion ((finite_Icc _ _).subset fun _ m => m.1) fun i _ => c i)⟩ ⟨_, b⟩
  exact ⟨k, abs_le.2 ⟨l.1, by simpa using l.2⟩, fun y m => (u.ge (mem_univ ⟨y, m⟩) :)⟩
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.holomorphic_polydisc_bounds
