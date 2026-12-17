import Proofs.modular_form_periodicity
import Proofs.analytic_factorization_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt unit_product stability_inverse analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property fiber_set_bounded_dependence_structure inner_product_of_Z_up)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {ψ : vec_2 D.n ℝ → ℂ} {k : ℕ} {x : vec_2 D.n ℝ} {Z Z' n : vec_2 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (vec_2 D.n ℂ)} {W : AddSubmonoid (vec_2 D.n ℂ)}
  {ι : Type} {v : ι → vec_2 D.n ℂ}

variable (ψ k x Z S W) in
def bounded_on_lattice_shift : Prop := ∀ s ∈ W, base_change_data x (s + Z) ∧ ‖val ψ k x (s + Z)‖ ≤ S
variable (cn : image_density_property) (h : Ab 𝒲) (w : ∀ s ∈ W, s ∈ 𝒲)
include cn h w
theorem bounded_on_lattice_shift.approximate_function (b : bounded_on_lattice_shift ψ k x Z S W) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (d : equal_distance_configuration ψ k n P c) (hn : ∀ r : ℝ, (r : ℂ) • n ∈ W) {t : ℝ}
    (t0 : 0 ≤ t) : bounded_on_lattice_shift ψ k x ((I * t) • n + Z) (Real.exp (c * t) * S) W := fun s hs => by
  have o := (b s hs).1
  have m1 := add_mem (w s hs) m
  have double_poly_map : n ∈ 𝒲 := by simpa using w _ (hn 1)
  have co := fun (ζ : ℂ) z => cocycle_property (ψ := ψ) (k := k) cn h hx m1 (𝒲.smul_mem ζ double_poly_map) o (d.ok _ (inverse_branch_satisfies_equation o).1 ζ z)
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (h.gamma_in_level3_implies_L_property m1) x hx _ (inverse_branch_satisfies_equation o)).1)
  have i := t0.trans_eq (iterate_le_g_r t).symm
  rw [add_left_comm, (co _ i).2, norm_div, div_le_iff₀ j, mul_assoc]
  refine ⟨(co _ i).1, d.max_bound_bounded_arithmetic_instances_3_2 _ (inverse_branch_satisfies_equation o).1 _ (fun r => ?_) t t0⟩
  have := (b _ (add_mem (hn r) hs)).2
  rwa [add_assoc, (co _ (ofReal_im r).ge).2, norm_div, div_le_iff₀ j] at this
variable (d : ∀ i, equal_distance_configuration ψ k (v i) P c ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ W)
include d
theorem bounded_on_lattice_shift.height_sum_le_bounded_arithmetic_instances_3 (b : bounded_on_lattice_shift ψ k x 0 S W) (hx : x ∈ D.X) {t : ι → ℝ} (t0 : ∀ i, 0 ≤ t i) (s : Finset ι) :
    bounded_on_lattice_shift ψ k x (∑ i ∈ s, (I * t i) • v i) (Real.exp (c * ∑ i ∈ s, t i) * S) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using b
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, mul_add, Real.exp_add, mul_assoc]
    exact ih.approximate_function cn h w hx (sum_mem fun i _ => by rw [mul_smul]; exact 𝒲.smul_mem _ (w _ ((d i).2 _))) (d i).1 (d i).2 (t0 i)
theorem shift (hx : x ∈ D.X) (m : Z ∈ 𝒲) (o : base_change_data x Z) (r : ι → ℝ) (s : Finset ι) : base_change_data x (∑ i ∈ s, (r i : ℂ) • v i + Z) ∧
    ((∀ i, ∃ m : ℤ, r i = P * m) → val ψ k x (∑ i ∈ s, (r i : ℂ) • v i + Z) = val ψ k x Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_add]; exact ⟨o, fun _ => rfl⟩
  | insert i s n ih =>
    have co := cocycle_property (ψ := ψ) (k := k) cn h hx (add_mem (sum_mem fun i _ => w _ ((d i).2 (r i))) m) (w _ ((d i).2 (r i))) ih.1
      ((d i).1.ok _ (inverse_branch_satisfies_equation ih.1).1 _ (ofReal_im _).ge)
    rw [Finset.sum_insert n, add_assoc]
    refine ⟨co.1, fun e => co.2.trans ?_⟩
    obtain ⟨m, e'⟩ := e i
    rw [e', (d i).1.affine_transform _ (inverse_branch_satisfies_equation ih.1).1]
    exact ih.2 e
theorem lift_to_extended_index [Fintype ι] (hψ : D.smooth_decay_condition ψ) (ch : chart_data_structure D) (P0 : 0 < P) (sp : ∀ s ∈ W, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i)
    {K : Set (vec_2 D.n ℝ)} (hK : IsCompact K ∧ K ⊆ D.X) : ∃ S, ∀ x ∈ K, bounded_on_lattice_shift ψ k x 0 S W := by
  have ok : ∀ x ∈ D.X, ∀ r : ι → ℝ, base_change_data x (∑ i, (r i : ℂ) • v i) := fun x hx r => by
    simpa only [add_zero] using (shift cn h w d hx (zero_mem _) (lift_condition_for_members hx) r Finset.univ).1
  have m : ∀ z : ι → ℂ, ∑ i, z i • v i ∈ 𝒲 := fun z => sum_mem fun i _ => 𝒲.smul_mem _ (by simpa using w _ ((d i).2 1))
  obtain ⟨S, hS⟩ := (((isCompact_closedBall (0 : ι → ℝ) P).image (f := fun r i => (r i : ℂ)) (by fun_prop)).prod
    (hK.1.image_of_continuousOn (ch.analytic.2.mono hK.2))).exists_bound_of_continuousOn
      (f := fun q : (ι → ℂ) × (Fin ch.N → ℂ) => val ψ k (ch.pt q.2) (∑ i, q.1 i • v i)) (by
        rintro ⟨_, _⟩ ⟨⟨r, -, rfl⟩, x, hx, rfl⟩
        have u := (ch.bij.2 x (hK.2 hx)).1
        exact (analytic_at_product_point cn hψ ch (F := fun z : ι → ℂ => ∑ i, z i • v i) (Finset.analyticAt_fun_sum _ fun i _ =>
          AnalyticAt.smul (f := fun z : ι → ℂ => z i) (g := fun _ => v i) (analyticAt_pi_iff.1 analyticAt_id i) analyticAt_const) (fun z => h.gamma_in_level3_implies_L_property (m z)) u
            (ok _ (ch.bij.1 _ u).1 r)).continuousAt.continuousWithinAt)
  refine ⟨S, fun x hx s hs => ?_⟩
  obtain ⟨r, rfl⟩ := sp s hs
  rw [add_zero]
  refine ⟨ok x (hK.2 hx) r, ?_⟩
  choose n r' height_zero_real r1 e using fun i => truncated_composition_in_kernel P0 (r i)
  have b := hS (_, _) ⟨⟨r', mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg P0.le).2 fun i => (Real.norm_of_nonneg (height_zero_real i)).trans_le (r1 i)),
    rfl⟩, x, hx, rfl⟩
  have e' : ∑ i, (r i : ℂ) • v i = ∑ i, ((P * n i : ℝ) : ℂ) • v i + ∑ i, (r' i : ℂ) • v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, ← ofReal_add, ← e]
  rw [e', (shift cn h w d (hK.2 hx) (m _) (ok x (hK.2 hx) r') (fun i => P * n i) Finset.univ).2 fun i => ⟨_, rfl⟩,
    ← (ch.bij.2 x (hK.2 hx)).2.1]
  exact b

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
