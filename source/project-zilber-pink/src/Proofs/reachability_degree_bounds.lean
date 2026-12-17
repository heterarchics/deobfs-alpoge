import Mathlib
import Proofs.diophantine_approx_bound_4
import Proofs.bounded_approximation_existence
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix

theorem reachability_monotone {n : ℕ} {U : nat_le_mul_class n} {X X' : ℕ} (h : transfer_structure_congruence.bounded_rational_submodule U X) (l : X ≤ X') : transfer_structure_congruence.bounded_rational_submodule U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem power_bound_acyclic {R c : ℕ} (B : growth_param_conditions R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [gl_scaling_invariance.tower_law_A (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by norm_num))
  exact (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B p hc).trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by norm_num))

theorem common_denominator_clears_rationals {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem degree_bound_property_instance : prop_diophantine_approximation_bound := by
  intro D R z hB hn hz hab
  have h_coordinate_integral : coordinate_integrality ℂ R (unit_conjugate z) := fun j => by
    have h0 : vanishing_ideal_cone_geometry R (z j.1) := hz (j.1, ())
    exact fast_growing_bounds_algebraic.K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence (Fin D.n) R {unit_conjugate z} hB (by simpa using hn) (by
    rintro l rfl
    exact h_coordinate_integral)
  let spectral_gap_data : Set (vec_2 D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : nat_le_mul_class D.n, ∀ w, w ∈ T ↔ ∀ a ∈ spectral_gap_data, cast_vec_int_to_rat a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ spectral_gap_data, transfer_structure_congruence.integral_lift_result.dot_product (cast_vec_int_to_rat a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have h_k_g_snd : transfer_structure_congruence.integral_lift_result.involutive_structure T (A 1 R) := ⟨spectral_gap_data, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := transfer_structure_congruence.integral_lift_result.centralizer_span_property hB hn
  have exists_integer_valued_element_sharing_kernel := hk T (A 1 R) h_k_g_snd
  have z_in_reduction : z ∈ real_span_lie (D.minimal_sub_object z) := mem_real_span_sInf.2 fun _ h => h.2
  have hTm : T ≤ D.minimal_sub_object z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : vec_2 D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.minimal_sub_object z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : real_span_lie (D.minimal_sub_object z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (int_to_rat_coe r)) := real_span_le_iff.2 fun u hu => by
      show int_to_rat_coe r ⬝ᵥ int_to_rat_coe u = 0
      have h1 : int_to_rat_coe r ⬝ᵥ int_to_rat_coe u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [int_to_rat_coe, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have h_log_deriv_eq : int_to_rat_coe r ⬝ᵥ z = 0 := hW z_in_reduction
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using common_denominator_clears_rationals r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({unit_conjugate z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((int_to_rat_coe r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [h_log_deriv_eq, Complex.ofReal_zero]
      have h3 : unit_conjugate z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((int_to_rat_coe r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [unit_conjugate, int_to_rat_coe, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := hL _ hxU hden
    have reduction_coordinate_height_dichotomy : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
      · intro s hs
        obtain ⟨hsU, pfaffian_as_determinant_of_submatrix⟩ := hs
        have hsa : s = cast_vec_int_to_rat (fun i => (s i).num) := funext fun i => by
          simp only [cast_vec_int_to_rat]
          exact ((Rat.den_eq_one_iff _).1 (pfaffian_as_determinant_of_submatrix i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [unit_conjugate, dotProduct] using hsU (unit_conjugate z) rfl
        have ha : (fun i => (s i).num) ∈ spectral_gap_data := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (pfaffian_as_determinant_of_submatrix i).2
            rw [← (Rat.den_eq_one_iff _).1 (pfaffian_as_determinant_of_submatrix i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (pfaffian_as_determinant_of_submatrix i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at reduction_coordinate_height_dichotomy
    exact f1 ((mul_eq_zero.1 reduction_coordinate_height_dichotomy).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.shift_deriv (D.minimal_sub_object z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have hypothesis_z : z ∈ real_span_lie T := toR_mem_span_toR.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc cast_vec_int_to_rat a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [cast_vec_int_to_rat, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.minimal_sub_object z = T := le_antisymm (sInf_le ⟨hsub, hypothesis_z⟩) hTm
  rw [e]
  exact reachability_monotone exists_integer_valued_element_sharing_kernel (power_bound_acyclic hB hc)

end fast_growing_bounds_algebraic.approximation_valuation_bounds
