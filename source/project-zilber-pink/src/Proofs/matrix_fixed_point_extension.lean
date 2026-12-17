import Proofs.polynomial_function_family
import Proofs.lie_torus_eigenvalue
import Proofs.galois_descent_valuation_6
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix Polynomial
open L (parabolic_automorphism_structure)
variable {n m : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {U V W : nat_le_mul_class n} {A B π : sq_matrix n ℚ} {x y : vec_2 n K}

theorem matrix_intertwines_polynomial_eval {A : sq_matrix n K} {B : sq_matrix m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, intertwining_matrix_power h]
theorem proj (hk : (transpose_relation L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ transpose_relation L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : sq_matrix n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * transpose_relation L ℚ = transpose_relation L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (transpose_relation L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (transpose_relation L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : sq_matrix n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ transpose_relation L ℚ *ᵥ a = transpose_relation L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (transpose_relation L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (transpose_relation L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have witt_trunc_lift : (transpose_relation L ℚ)ᵀ = transpose_relation L ℚ := almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, trace_mul_comm]
  have e : πᵀ * transpose_relation L ℚ * π = transpose_relation L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, witt_trunc_lift, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem dual_annihilator_of_submodule {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem matrix_map_commutes_with_vector_action (A : sq_matrix n ℚ) (x : vec_2 n ℚ) : A.map Rat.cast *ᵥ cast_vec_to_field K x = cast_vec_to_field K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem linear_map_scalar_commute (φ : K →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (x : vec_2 n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem submodule_span_extension {S : Submodule K (vec_2 n K)} {g : sq_matrix n K} (h : ∀ a ∈ U, g *ᵥ cast_vec_to_field K a ∈ S) (m : x ∈ weighted_l1_ball K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem fixed_point_extension_to_span (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ weighted_l1_ball K U) : A.map Rat.cast *ᵥ x = x := by
  have := submodule_span_extension (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, matrix_map_commutes_with_vector_action, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem fixed_point_implies_span_membership (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ weighted_l1_ball K U :=
  almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun φ => h _ (by rw [← linear_map_scalar_commute, e])
theorem ad_action_preserves_submodule {S : Submodule K (vec_2 n K)} (h : ∀ a ∈ U, ∀ b ∈ U, cast_vec_to_field K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ weighted_l1_ball K U) (m' : y ∈ weighted_l1_ball K U) :
    ad L K x *ᵥ y ∈ S := submodule_span_extension (fun a u => by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (submodule_span_extension (fun b v => by
    rw [show ad L K (cast_vec_to_field K a) = _ from (map_ad_map (Rat.castHom K) a).symm]; exact (matrix_map_commutes_with_vector_action (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem membership_in_W_from_valuation (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : submodule_stability_property := fun D U y 𝔱 x ρ hU ⟨a₀, u1, double_submodule_via_product⟩ mt it twisted_coeval_term F _ _ a g ha e hg z hz => by
  have hk := almost_complex_lattice_automorphic.L.M_nonsingular (R := ℚ) D.mem
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := proj hk fun w => bounded_lattice_approximation.lie_module_property (bounded_lattice_approximation.strong_implies_weak_condition hU)
  have pow_four_le_two_pow : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (property_N D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((almost_complex_lattice_automorphic.L.real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x ρ).mulVecLin .id)).2
    (fun a m => (almost_complex_lattice_automorphic.L.coe_matrix_vecMul_commute ρ a).trans (congrArg int_to_rat_coe (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : sq_matrix D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : sq_matrix D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have abs_le_one_cases : ∀ v : vec_2 D.n ℚ, ι ∘ cast_vec_to_field F v = cast_vec_to_field K v := fun v => funext fun _ => map_ratCast ι _
  refine fixed_point_implies_span_membership pow_four_le_two_pow (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ cast_vec_to_field K z ∈ weighted_l1_ball K U := fun z m => fixed_point_implies_span_membership pow_four_le_two_pow (by
    rw [← abs_le_one_cases, ← c2, ← c1, ← c2, fixed_point_extension_to_span p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.is_good_transform D.L (ι.mapMatrix a) := invertibility_preserved_under_map ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, abs_le_one_cases]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have nat_log_eval := mulVec_injective_of_isUnit ha.1
  have q_bracket_bound : ∀ v : vec_2 D.n K, π.map Rat.cast *ᵥ v ∈ weighted_l1_ball K U := fun v => almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun φ => by rw [linear_map_scalar_commute]; exact p1 _
  have pm_identity : ∀ A : sq_matrix D.n K, (∀ v ∈ weighted_l1_ball K U, A *ᵥ v ∈ weighted_l1_ball K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, fixed_point_extension_to_span p2 (h _ (q_bracket_bound v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ weighted_l1_ball K 𝔱 := fun m o v c => fixed_point_implies_span_membership (twisted_coeval_term m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← intertwining_matrix_power e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ weighted_l1_ball K 𝔱 → g *ᵥ v = v := fun v c => nat_log_eval (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, fixed_point_extension_to_span it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (transpose_relation D.L ℚ) = transpose_relation D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := invertibility_preserved_under_map (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.is_good_transform D.L ρ)
  refine index_type_constructor (g := g) hk (by simpa only [one_mul] using pm_identity 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => pm_identity _ fun v => ad_action_preserves_submodule
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (q_bracket_bound u)) ((matrix_map_commutes_with_vector_action π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => fixed_point_extension_to_span p2 (almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun φ => double_submodule_via_product _ ?_)) ?_ ?_ (pm_identity g fun _ => submodule_span_extension hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => nat_log_eval ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix two_pow_le_ack_three
    rwa [map_mul, map_mul, k] at this
  · rw [← linear_map_scalar_commute, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (cast_vec_to_field K a₀) from map_ad_map (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), parabolic_automorphism_structure.mul (parabolic_automorphism_structure.action_preserves_membership ha.2 i) (parabolic_automorphism_structure.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((matrix_intertwines_polynomial_eval e.symm _).trans (by
      rw [dual_annihilator_of_submodule (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [parabolic_automorphism_structure.commutator_x ha.2, mulVec_zero]
    exact ad_action_preserves_submodule (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
