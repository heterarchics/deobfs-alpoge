import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.eigenvalue_quotient_action
import Proofs.complex_exp_fundamentals

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

theorem has_sum_congr_algebraic_lattice_fourier_analysis {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem injective_has_sum_implies_zero {α d : Type} [Fintype d] {κ : α → d → ℤ} (i : Function.Injective κ) {B : α → ℂ}
    (h : ∀ u : d → ℝ, HasSum (fun a => B a * ex (2 * ∑ s, κ a s * u s)) 0) (a : α) : B a = 0 := by
  classical
  have s : Summable fun a => ‖B a‖ := by simpa [complex_exp_at_zero_equals_one] using (h 0).summable.norm
  have S : Summable fun a => B a • UnitAddTorus.mFourier (κ a) :=
    .of_norm (by simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using s)
  have z : ∑' a, B a • UnitAddTorus.mFourier (κ a) = 0 := by
    ext x
    choose u hu using fun s => QuotientAddGroup.mk_surjective (x s)
    obtain rfl : x = fun s => (u s : UnitAddCircle) := funext fun s => (hu s).symm
    refine (ContinuousMap.hasSum_apply S.hasSum _).unique ?_
    refine has_sum_congr_algebraic_lattice_fourier_analysis (h u) fun a => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Complex.ofReal_sum, Finset.mul_sum, complex_exp_finset_sum]
    refine congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
    rw [ex]
    congr 1
    push_cast
    ring
  obtain ⟨L, hL⟩ : ∃ L : C(UnitAddTorus d, ℂ) →L[ℂ] _, ∀ k, L (UnitAddTorus.mFourier k) =
    UnitAddTorus.mFourierLp 2 k := ⟨_, fun _ => rfl⟩
  have := (innerSL ℂ (UnitAddTorus.mFourierLp 2 (κ a))).hasSum (L.hasSum (z ▸ S.hasSum))
  simp only [map_smul, hL, map_zero, innerSL_apply_apply, orthonormal_iff_ite.1 UnitAddTorus.orthonormal_mFourier,
    i.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  refine (hasSum_ite_eq a (B a)).unique (has_sum_congr_algebraic_lattice_fourier_analysis this fun b => ?_)
  by_cases e : b = a
  · simp [e]
  · simp [e, Ne.symm e]

theorem has_sum_finite_product {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine has_sum_congr_algebraic_lattice_fourier_analysis this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem lattice_gauss_sum_convergence {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (1 / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b))) := by
  obtain ⟨c, c₀, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (summable_gaussian_decay.mul_left _) fun l => gaussian_quadratic_form_bound (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := affine_transform Ω (replace_form (project_to_tail b)))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine has_sum_congr_algebraic_lattice_fourier_analysis (s.hasSum.mul_left (ex (cast_to_complex (replace_form (project_to_tail b)).1 ⬝ᵥ affine_transform Ω (replace_form (project_to_tail b))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  have e₁ : cast_to_complex (replace_form (project_to_tail b)).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [cast_to_complex, replace_form, project_to_tail, div_eq_inv_mul]
  have e₂ : cast_to_complex (replace_form (project_to_tail b)).2 = (r : ℂ)⁻¹ • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [cast_to_complex, replace_form, project_to_tail, div_eq_inv_mul]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [affine_transform, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h.1 u w, two_smul]
  field_simp
  ring

theorem multi_row_lattice_sum_product {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (1 / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail (m j)))) := by
  refine has_sum_congr_algebraic_lattice_fourier_analysis ((has_sum_finite_product fun j => lattice_gauss_sum_convergence z h (m j)).tsum_fiberwise (quadratic_form_entry m)) fun M => ?_
  have e : quadratic_form_entry m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | quadratic_form_entry m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, quadratic_form_entry m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => quadratic_form_entry m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (1 / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f k => ?_
  rw [← (Finset.mem_filter.1 k).2, Finset.prod_mul_distrib, ← complex_exp_finset_sum, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), ih]
  · congr 2
    simp only [quadratic_form_entry, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem row_at_label {g r l : ℕ} (z : r ≠ 0) (x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → ℂ) :
    (∀ Ω, symmetric_positive_definite_imaginary Ω → ∑ m, x m * ∏ j, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail (m j))) = 0) ↔
      ∀ M, ∑ m, x m * row m (ex (1 / r ^ 2)) M = 0 := by
  have H : ∀ Ω, symmetric_positive_definite_imaginary Ω → HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail (m j)))) := fun Ω h => by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (multi_row_lattice_sum_product z h m).mul_left (x m)
  refine ⟨fun a M => ?_, fun a Ω h => (H Ω h).unique (by simpa only [a, zero_mul] using hasSum_zero)⟩
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine (mul_eq_zero.1 (injective_has_sum_implies_zero (κ := Function.uncurry) (B := fun M => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
    ex ((∑ i, M i i * Complex.I) / r ^ 2)) Function.uncurry_injective (fun u => ?_) M)).resolve_right (complex_exp_ne_zero_complex_exponential_fundamentals _)
  let Ω : Matrix (Fin g) (Fin g) ℂ := .of fun i i' =>
    (if i = i' then Complex.I else 0) + (r ^ 2 * (u (i, i') + u (i', i)) : ℝ)
  have h : symmetric_positive_definite_imaginary Ω := by
    refine ⟨IsSymm.ext fun i j => by simp [Ω, eq_comm, add_comm], ?_⟩
    have : Ω.map Complex.im = 1 := by
      ext i j
      simp only [Ω, map_apply, of_apply, Complex.add_im, Complex.ofReal_im, one_apply]
      split_ifs <;> simp
    rw [this]
    exact PosDef.one
  convert a Ω h ▸ H Ω h using 2 with M
  by_cases y : ∀ i i', M i i' = M i' i
  · rw [mul_assoc, ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    have : ∑ i, ∑ i', (M i i' : ℂ) * u (i', i) = ∑ i, ∑ i', (M i i' : ℂ) * u (i, i') := by
      rw [Finset.sum_comm]
      simp only [y _ _]
    simp only [Ω, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Fintype.sum_prod_type, Function.uncurry_apply_pair, Complex.ofReal_add, Complex.ofReal_mul,
      mul_left_comm _ ((r ^ 2 : ℝ) : ℂ), ← Finset.mul_sum, this]
    push_cast
    generalize ∑ x, (M x x : ℂ) * Complex.I = t
    field_simp
    ring
  · have : ∀ m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, row m (ex (1 / r ^ 2)) M = 0 := fun m =>
      Finset.sum_eq_zero fun f k => absurd (fun i i' => by
        rw [← (Finset.mem_filter.1 k).2]
        exact Finset.sum_congr rfl fun j _ => mul_comm ..) y
    simp only [this, mul_zero, Finset.sum_const_zero, zero_mul]

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
