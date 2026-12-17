import Proofs.adjoint_trace_form
import Proofs.algebraic_group_decomposition
import Proofs.cayley_transform_lie_algebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module
variable {n n' : ℕ} {U V : rational_submodule n} {y : vec_2 n ℝ}

theorem span_rational_characterization {R : Type} [Field R] [CharZero R] {y : vec_2 n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (vec_2 n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem toR_mem_span_toR : y ∈ real_span_lie U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := span_rational_characterization
theorem membership_digit_char {y : vec_2 n ℂ} : y ∈ cons_bit U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := span_rational_characterization
theorem coe_mem_real_span {x : vec_2 n ℚ} (h : x ∈ U) : int_to_rat_coe x ∈ real_span_lie U := Submodule.subset_span ⟨x, h, rfl⟩
theorem coe_mem_real_span_iff {x : vec_2 n ℚ} : int_to_rat_coe x ∈ real_span_lie U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (toR_mem_span_toR.1 h φ), coe_mem_real_span⟩
theorem real_span_le_iff {W : Submodule ℝ (vec_2 n ℝ)} : real_span_lie U ≤ W ↔ ∀ x ∈ U, int_to_rat_coe x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem real_span_mono : real_span_lie U ≤ real_span_lie V ↔ U ≤ V := real_span_le_iff.trans (forall₂_congr fun _ _ => coe_mem_real_span_iff)
theorem mem_real_span_top : y ∈ real_span_lie ⊤ := toR_mem_span_toR.2 fun _ => trivial
theorem real_span_inf : real_span_lie (U ⊓ V) = real_span_lie U ⊓ real_span_lie V := Submodule.ext fun _ => by
  simp only [toR_mem_span_toR, Submodule.mem_inf, forall_and]
theorem complex_span_inf : cons_bit (U ⊓ V) = cons_bit U ⊓ cons_bit V := Submodule.ext fun _ => by
  simp only [membership_digit_char, Submodule.mem_inf, forall_and]
theorem mem_real_span_sInf {S : Set (rational_submodule n)} : y ∈ real_span_lie (sInf S) ↔ ∀ U ∈ S, y ∈ real_span_lie U := by
  simp only [toR_mem_span_toR, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem coe_add_2 (x x' : vec_2 n ℚ) : int_to_rat_coe (x + x') = int_to_rat_coe x + int_to_rat_coe x' := funext fun _ => Rat.cast_add _ _
theorem real_span_sup : real_span_lie (U ⊔ V) = real_span_lie U ⊔ real_span_lie V := by
  refine le_antisymm (real_span_le_iff.2 fun x h => ?_) (sup_le (real_span_mono.2 le_sup_left) (real_span_mono.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact coe_add_2 a b ▸ Submodule.add_mem_sup (coe_mem_real_span ha) (coe_mem_real_span hb)
theorem coe_matrix_vecMul_commute (α : Matrix (Fin n') (Fin n) ℚ) (x : vec_2 n ℚ) : rational_to_real_matrix α *ᵥ int_to_rat_coe x = int_to_rat_coe (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem coe_matrix_mul {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : rational_to_real_matrix (α * β) = rational_to_real_matrix α * rational_to_real_matrix β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem coe_matrix_one : rational_to_real_matrix (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem qlinear_map_matrix_vecMul_commute (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : vec_2 n ℝ) : φ ∘ (rational_to_real_matrix α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [rational_to_real_matrix, mulVec, dotProduct, ← Rat.smul_def]
theorem span_rational_comap_iff {α : Matrix (Fin n') (Fin n) ℚ} {U' : rational_submodule n'} : y ∈ real_span_lie (U'.comap α.mulVecLin) ↔ rational_to_real_matrix α *ᵥ y ∈ real_span_lie U' := by
  simp only [toR_mem_span_toR, qlinear_map_matrix_vecMul_commute, Submodule.mem_comap, mulVecLin_apply]
theorem span_map_eq_map_span (α : Matrix (Fin n') (Fin n) ℚ) : real_span_lie (U.map α.mulVecLin) = (real_span_lie U).map (rational_to_real_matrix α).mulVecLin := by
  simp only [real_span_lie, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, coe_matrix_vecMul_commute]
theorem finrank_real_span_eq_rational : finrank ℝ (real_span_lie U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : real_span_lie U = Submodule.span ℝ (Set.range fun k => int_to_rat_coe (b k)) := le_antisymm (real_span_le_iff.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [int_to_rat_coe, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => coe_mem_real_span (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : structure_alt_jac n}
theorem ad_real_commutes_with_coe (x : vec_2 n ℚ) : ad L ℝ (int_to_rat_coe x) = rational_to_real_matrix (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, rational_to_real_matrix, int_to_rat_coe, Matrix.sum_apply]
theorem ad_real_mulVec_coe (x x' : vec_2 n ℚ) : ad L ℝ (int_to_rat_coe x) *ᵥ int_to_rat_coe x' = int_to_rat_coe (ad L ℚ x *ᵥ x') := by
  rw [ad_real_commutes_with_coe, coe_matrix_vecMul_commute]
theorem linear_map_ad_mulVec_compat (φ : ℝ →ₗ[ℚ] ℚ) (y : vec_2 n ℝ) (x : vec_2 n ℚ) : φ ∘ (ad L ℝ y *ᵥ int_to_rat_coe x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie (φ ∘ y), ← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe, ad_antisymmetric_simultaneous_diagonalization_lie y]
  exact funext fun i => φ.map_neg _
theorem ad_real_span_closure {W : Submodule ℝ (vec_2 n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ int_to_rat_coe x ∈ W) : ∀ x ∈ real_span_lie U, ad L ℝ y *ᵥ x ∈ W :=
  (real_span_le_iff (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem ad_real_span_pair_closure {W : Submodule ℝ (vec_2 n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, int_to_rat_coe (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ real_span_lie U, ∀ x' ∈ real_span_lie V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => ad_real_span_closure fun x' b => ?_
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  refine neg_mem (ad_real_span_closure (fun z c => ?_) x a)
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_mulVec_coe]
  exact neg_mem (h z c x' b)

variable {D : flatness_data} {U V : rational_submodule D.n} {x y : vec_2 D.n ℝ}
theorem sub_implies_lie_sub (h : D.Sub U) : Lie.Sub D.L (real_span_lie U) := ad_real_span_pair_closure fun x a x' b => coe_mem_real_span (h x a x' b)
theorem mem_iff_ad_zero {z : vec_2 D.n ℚ} : z ∈ D.center_submodule U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [flatness_data.center_submodule]
theorem mem_span_iff_ad_zero : y ∈ real_span_lie (D.center_submodule U) ↔ ∀ x ∈ real_span_lie U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => ad_real_span_pair_closure (W := ⊥) (fun x a z b => ?_) x a y h, fun h => toR_mem_span_toR.2 fun φ => mem_iff_ad_zero.2 fun x a => ?_⟩
  · rw [mem_iff_ad_zero.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe, h _ (coe_mem_real_span a)]
    exact funext fun _ => φ.map_zero
theorem sub_sInf {S : Set (rational_submodule D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem unnamed_simultaneous_diagonalization_lie (h : y ∈ D.X) : D.good_sequence_properties (D.minimal_sub_object y) y := ⟨h, sub_sInf fun _ => And.left, mem_real_span_sInf.2 fun _ => And.right⟩
theorem strong_implies_weak_condition (h : D.good_sequence_properties U y) : D.compatible_tau_lie U y := ⟨h.1, h.2.1, fun _ a => sub_implies_lie_sub h.2.1 y h.2.2 _ (coe_mem_real_span a)⟩
theorem inter_simultaneous_diagonalization_lie (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) : D.compatible_tau_lie (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => real_span_inf.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem ad_y_squared_neg_one (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_meet_eq_double_dim (h : D.compatible_tau_lie U y) : finrank ℝ ↥(real_span_lie U ⊓ D.pp y) = 2 * D.ex_mem_degree_sum U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := real_span_lie U ⊓ D.pp y) (q := real_span_lie U ⊓ D.pp y) fun x a =>
    ⟨ad_real_span_closure h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((ad_y_squared_neg_one h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem coeff_in_W_of_sum_mem (hc : Lie.main_structural_properties) (co : Lie.gaussian_integral_decomposition) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨nat_index_eq, -, -, -, -, -, pair_two_eq_add⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, box_power, rfl⟩ := nat_index_eq.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le box_power.1, (pair_two_eq_add b box_power).2.2⟩

end almost_complex_lattice_automorphic.L
