import Proofs.cartan_image_integer_matrix
import Proofs.galois_ring_automorphism
import Proofs.lie_bracket_weight_vectors

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix LieAlgebra LieModule LieSubalgebra almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.Lie

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {r : ℕ}
theorem lie_algebra_basis_existence {A : Matrix (Fin r) (Fin r) ℤ} (dA : A.det ≠ 0) (two : ∀ i, A i i = 2) {e f : Fin r → 𝔤} (e0 : ∀ i, e i ≠ 0)
    (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i) (hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i)
    (eval_shifted : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (g : lieSpan ℂ 𝔤 (Set.range e ∪ Set.range f) = ⊤) :
    ∃ (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H), b.A = A ∧ b.e = e ∧ b.f = f := by
  have li : LinearIndependent ℂ fun i => ⁅e i, f i⁆ := Fintype.linearIndependent_iff.2 fun c h => congrFun
    (eq_zero_of_mulVec_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) (by rw [← Int.cast_det]; exact Int.cast_ne_zero.2 dA)
      (funext fun i => (smul_eq_zero.1 (show (∑ j, (A i j : ℂ) * c j) • e i = 0 by
        have := congrArg (fun x => ⁅x, e i⁆) h
        simp only [sum_lie, smul_lie, he, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul] at this
        simpa only [mul_comm] using this)).resolve_right (e0 i)))
  refine ⟨_, ⟨A, fun i => ⁅e i, f i⁆, e, f, rfl, g, li, nondegenerate_of_det_ne_zero dA, fun i => ⟨li.ne_zero i, rfl, ?_, ?_⟩,
    fun i j => ?_, he, hf, eval_shifted⟩, rfl, rfl, rfl⟩
  · rw [he, two, two_smul, two_smul]
  · rw [hf, two, neg_smul, two_smul, two_smul]
  · rw [leibniz_lie, he, hf]; simp
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem killing_form_is_killing_lie_algebra_intertwining (K : LieIdeal ℂ 𝔤) : IsKilling ℂ K := ⟨eq_bot_iff.2 fun x a => Subtype.ext
  ((LieSubmodule.mem_bot _).1 (K.isCompl_killingCompl.inf_eq_bot.le ⟨x.2, (LieIdeal.mem_killingCompl ℂ _ _).2 fun y b => by
    have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
    rwa [LieIdeal.killingForm_eq] at this⟩))⟩
theorem killing_projection_exists (K : LieIdeal ℂ 𝔤) : ∃ p : 𝔤 →ₗ[ℂ] 𝔤, (∀ x, p x ∈ K ∧ x - p x ∈ K.killingCompl ℂ 𝔤) ∧ (∀ x ∈ K, p x = x) ∧
    ∀ x y : 𝔤, p ⁅x, y⁆ = ⁅x, p y⁆ := by
  have c := LieSubmodule.isCompl_toSubmodule.2 K.isCompl_killingCompl
  have a : ∀ x ∈ K, Submodule.projection _ _ c x = x := fun x h => Submodule.projection_apply_left c ⟨x, h⟩
  have b : ∀ x, Submodule.projection _ _ c x ∈ K ∧ x - Submodule.projection _ _ c x ∈ K.killingCompl ℂ 𝔤 := fun x =>
    ⟨Submodule.projection_apply_mem c x, (Submodule.projection_apply_eq_zero_iff c).1 (by
      rw [map_sub, a _ (Submodule.projection_apply_mem c x), sub_self])⟩
  refine ⟨_, b, a, fun x y => ?_⟩
  rw [← a _ (K.lie_mem (b y).1), ← sub_eq_zero, ← map_sub, ← lie_sub]
  exact (Submodule.projection_apply_eq_zero_iff c).2 (LieSubmodule.lie_mem _ (b y).2)
theorem simple_from_connected_cartan {H : LieSubalgebra ℂ 𝔤} (b : Basis (Fin r) H) (height_zero_real : 0 < r) (two : ∀ i, b.A i i = 2)
    (con : ∀ S : Set (Fin r), S.Nonempty → (∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) → S = Set.univ) : IsSimple ℂ 𝔤 := by
  have h : ∀ (K : LieIdeal ℂ 𝔤) i, b.e i ∈ K → b.h i ∈ K := fun K i a => (b.sl2 i).lie_e_f ▸ lie_mem_left ℂ 𝔤 K _ _ a
  have z : ∀ (K : LieIdeal ℂ 𝔤) (c : ℤ) x, c ≠ 0 → c • x ∈ K → x ∈ K := fun K c x a m =>
    (K.toSubmodule.smul_mem_iff (Int.cast_ne_zero (α := ℂ).2 a)).1 (by rwa [Int.cast_smul_eq_zsmul])
  have t : ∀ K : LieIdeal ℂ 𝔤, (∀ i, b.e i ∈ K) → K = ⊤ := fun K a => eq_top_iff.2 fun x _ =>
    lieSpan_le (K := K.toLieSubalgebra).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 fun i =>
      z K (-b.A i i) _ (by rw [two]; decide) (b.lie_h_f i i ▸ lie_mem_left ℂ 𝔤 K _ _ (h K i (a i)))))
      (b.span_ef.ge trivial)
  refine ⟨fun K => or_iff_not_imp_right.2 fun k => ?_, fun a => (b.sl2 ⟨0, height_zero_real⟩).h_ne_zero
    ((b.sl2 _).lie_e_f.symm.trans (trivial_lie_zero _ _ _ _))⟩
  have s := con {i | b.e i ∉ K} (not_forall.1 (mt (t K) k)) fun i a j d m =>
    a (z K _ _ d (b.lie_h_e i j ▸ lie_mem_left ℂ 𝔤 K _ _ (h K j m)))
  obtain ⟨p, p1, -, two_pow_le_ack_three⟩ := killing_projection_exists K
  refine eq_bot_of_isCompl_top (t _ (fun i => ?_) ▸ K.isCompl_killingCompl)
  obtain ⟨c, e⟩ := weight_vector_is_scalar_multiple_of_root_vector b (i := i) (y := p (b.e i)) fun x => by
    rw [← two_pow_le_ack_three, ← map_smul, b.baseSupp_apply_smul_e]; rfl
  have c0 : c = 0 := by_contra fun c0 => (s.ge trivial : b.e i ∉ K) ((K.toSubmodule.smul_mem_iff c0).1 (e ▸ (p1 _).1))
  simpa [← e, c0] using (p1 (b.e i)).2
end

variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
theorem element_in_span_top (x : vec_2 n ℂ) : x ∈ cons_bit ⊤ := almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.2 fun _ => trivial
theorem nonsingular_implies_nonzero_det (h : finite_type_cartan_matrix A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  have := p.det_pos
  rw [det_mul, z, zero_mul] at this
  exact this.false
include P left_kernel_of_one_minus_eps
theorem polynomial_nat_bounded_by_power : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (_ : IsKilling ℂ 𝔤)
    (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H) (j : 𝔤 →ₗ[ℂ] vec_2 n ℂ) (p : sq_matrix n ℂ), b.A = A ∧ Function.Injective j ∧
    (∀ x y, j ⁅x, y⁆ = B L (j x) (j y)) ∧ (∀ i, j (b.e i) = P.e i ∧ j (b.f i) = P.f i) ∧ LinearMap.range j = vanishing_propagation L P.e P.f ∧
    (∀ x, p *ᵥ x ∈ vanishing_propagation L P.e P.f ∧ p * almost_complex_lattice_automorphic.ad L ℂ x = almost_complex_lattice_automorphic.ad L ℂ x * p) ∧ ∀ x ∈ vanishing_propagation L P.e P.f, p *ᵥ x = x := by
  letI := left_right_mul L ℂ
  letI := la L ℂ
  have := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  let K : LieIdeal ℂ (vec_2 n ℂ) := { vanishing_propagation L P.e P.f with lie_mem := fun h => witt_ideal P (element_in_span_top _) h }
  have := killing_form_is_killing_lie_algebra_intertwining K
  have t := three_way_shifted_sum P
  obtain ⟨H, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := lie_algebra_basis_existence (𝔤 := K) (nonsingular_implies_nonzero_det P.eval_shift_hom.1) P.eval_shift_hom.1.two (e := fun i => ⟨P.e i, e_i_in_minimal_lie_sub i⟩)
    (f := fun i => ⟨P.f i, f_i_in_minimal_lie_sub i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.unit_factor_of_two i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.eval_shifted i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := minimal_lie_sub_is_least (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, e_i_in_minimal_lie_sub i⟩) ∪
        Set.range fun i => ⟨P.f i, f_i_in_minimal_lie_sub i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := killing_projection_exists K
  refine ⟨K, _, _, inferInstance, simple_from_connected_cartan b P.eval_shift_hom.2 (bound_iterated ▸ P.eval_shift_hom.1.two) (bound_iterated ▸ P.eval_shift_hom.1.con), this, H, b, K.incl.toLinearMap,
    LinearMap.toMatrix' p, bound_iterated, Subtype.val_injective, fun _ _ => rfl, fun i => by rw [k_leq_R_bound, card_le_two_pow_T]; exact ⟨rfl, rfl⟩,
    Submodule.range_subtype _, fun x => ⟨?_, ext_of_mulVec_single fun i => ?_⟩, fun x a => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exacts [(p1 x).1, two_pow_le_ack_three _ _, p2 x a]
theorem centralizer_zero {x : vec_2 n ℂ} (h : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 :=
  almost_complex_lattice_automorphic.L.ad_trivial_kernel left_kernel_of_one_minus_eps (ext_of_mulVec_single fun i => (LinearMap.mem_ker.1 (LT.A.gen P (W := LinearMap.ker (B L x)) (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (b_jacobi_identity x u v).trans (by rw [a, b]; simp)) h (element_in_span_top _))).trans (zero_mulVec _).symm)
theorem separating_polynomial_existence_for_L : finite_dg_structure L := by
  refine ⟨Nat.pos_of_ne_zero fun z => (P.mem ⟨0, P.eval_shift_hom.2⟩).1 (funext fun i => (Fin.cast z i).elim0), fun U h => ?_⟩
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, -, -, -, delta_x_expansion_sum, delta_eq_difference, h_main_implication, -⟩ := polynomial_nat_bounded_by_power P left_kernel_of_one_minus_eps
  have c : ∀ x, ∀ y ∈ cons_bit U, B L x y ∈ cons_bit U := fun x y a => Submodule.span_le (p := (cons_bit U).comap ((B L).flip y)).2 (by
    rintro _ ⟨u, -, rfl⟩
    refine Submodule.span_le (p := (cons_bit U).comap (B L (p_adic_val ℂ u))).2 ?_ a
    rintro _ ⟨v, w, rfl⟩
    exact Submodule.subset_span ⟨_, h u v w, ((congrArg (· *ᵥ p_adic_val ℂ v) (ad_commutes_with_cast u)).trans (matrix_rat_cast_vec_mul _ v)).symm⟩) (element_in_span_top x)
  refine (IsSimple.eq_bot_or_eq_top (R := ℂ) (L := 𝔤) { (cons_bit U).comap j with
    lie_mem := fun a => (congrArg (· ∈ cons_bit U) (delta_x_expansion_sum _ _)).mpr (c _ _ a) }).imp (fun e => eq_bot_iff.2 fun u a => ?_)
    fun e => eq_top_iff.2 fun u _ => ?_
  · have : p_adic_val ℂ u = 0 := centralizer_zero P left_kernel_of_one_minus_eps fun σ i => by
      obtain ⟨y, hy⟩ := h_main_implication.ge (witt_ideal P (element_in_span_top (p_adic_val ℂ u)) (e_i_in_minimal_lie_sub i))
      have z : y = 0 := (LieSubmodule.mem_bot _).1 (e.le (show j y ∈ cons_bit U by
        rw [hy, b_antisymmetric]; exact neg_mem (c _ _ (Submodule.subset_span ⟨u, a, rfl⟩))))
      rw [show p_adic_val ℂ u = S σ (p_adic_val ℂ u) from funext fun k => (map_ratCast σ _).symm, ← s_preserves_b, ← hy, z, map_zero, map_zero]
    exact funext fun k => Rat.cast_eq_zero.1 (congrFun this k)
  · obtain ⟨φ, t⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    have := LT.A.gen P (W := cons_bit U) (fun x _ => c x) (fun σ i => almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.2 fun φ => almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.1
      ((delta_eq_difference i).1 ▸ (e.ge trivial : j (b.e i) ∈ cons_bit U)) (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)) (element_in_span_top (p_adic_val ℂ u))
    exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun t _)).mp (almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.1 this φ)
theorem central_element_not_scalar (cm : matrix_entrywise_bounded_analytic E) (F : P.normalization_structure) (h : 3 ≤ Module.finrank ℚ E) :
    ∃ ω : sq_matrix n ℚ, (∀ z, ω * almost_complex_lattice_automorphic.ad L ℚ z = almost_complex_lattice_automorphic.ad L ℚ z * ω) ∧ ∀ q : ℚ, ω ≠ q • 1 := by
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, -, -, -, -, -, p1, p2⟩ := polynomial_nat_bounded_by_power P left_kernel_of_one_minus_eps
  by_contra! a
  choose q hq using fun φ : ℂ →ₗ[ℚ] ℚ => a (p.map φ) fun z => Matrix.ext fun i k => by
    have := congrArg φ (congrFun₂ (p1 (p_adic_val ℂ z)).2 i k)
    simp only [ad_commutes_with_cast, map_int_poly_to_rat, mul_apply, map_apply, map_sum, mul_comm (p _ _), ← Rat.smul_def, map_smul] at this
    simpa only [mul_apply, map_apply, mul_comm (φ _), smul_eq_mul] using this
  have i₀ : Fin r := ⟨0, P.eval_shift_hom.2⟩
  have k₀ : Fin n := ⟨0, (separating_polynomial_existence_for_L P left_kernel_of_one_minus_eps).1⟩
  have e : p = p k₀ k₀ • 1 := Matrix.ext fun i k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have x : φ (p i k) = _ := congrFun₂ (hq φ) i k
    have y : φ (p k₀ k₀) = _ := congrFun₂ (hq φ) k₀ k₀
    rw [map_sub, x]
    by_cases d : i = k <;> simp [y, one_apply, d])
  have o : p k₀ k₀ = 1 := smul_left_injective ℂ (P.mem i₀).1 (by
    have := p2 _ (e_i_in_minimal_lie_sub i₀)
    rwa [e, smul_mulVec, one_mulVec, ← one_smul ℂ (P.e i₀), smul_smul, mul_one] at this)
  rw [o, one_smul] at e
  have := cm.1
  obtain ⟨t, t1, t2⟩ := p_adic_main_theorem (fun L c => (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main L c).1) (bot_le (a := E)) (n := 3)
    (by rwa [IntermediateField.finrank_bot, mul_one]) id
  have s : ∀ k, k = t (.refl ℂ) ∨ k = t matrix_conjugate := fun k => by
    obtain ⟨σ, -, rfl : _ = k⟩ := t2 (.refl ℂ) k
    refine (transcendental_witness.iterate_R_ge_two cm (σ := .refl ℂ) (ρ := σ) fun a x y => ((F σ).resolve_right (fun z => s_nonzero_preservation (σ := σ) (P.mem i₀).1
      (centralizer_zero P left_kernel_of_one_minus_eps fun ρ i => ?_)) a x y).symm).imp (t1 _ _) (t1 _ _)
    have := orthogonal_complement_mem_iff.1 (exists_nonneg_weight_vector (L := L) (W := ⊥) (x := S σ (P.e i₀)) (fun v _ w (c : w = 0) => by rw [c, map_zero]; rfl) (z i₀)) _
      (p1 (S ρ (P.e i))).1
    rwa [e, one_mulVec] at this
  revert s
  generalize t (.refl ℂ) = x, t matrix_conjugate = y
  revert x y
  decide
end almost_complex_lattice_automorphic.Top.U
