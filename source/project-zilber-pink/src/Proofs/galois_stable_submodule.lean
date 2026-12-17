import Proofs.cartan_killing_lie_algebra
import Proofs.lie_subalgebra_weight_data
import Proofs.lattice_embedding_galois

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open Matrix LieAlgebra LieModule LieSubalgebra almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L Complex
open Module (finrank finBasis)
open Top (filtration_structure_filtration_weight_decomposition)
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} {U : nat_le_mul_class n} {V : Submodule ℂ (vec_2 n ℂ)}
  {s : Set (vec_2 n ℂ)} {t x y : vec_2 n ℂ} {v : Fin r → ℤ} {σ : fixed_weight_structure}

def integrality_conditions_main (V : Submodule ℂ (vec_2 n ℂ)) : nat_le_mul_class n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def ad_invariant_submodule_filtration_weight_decomposition (V : Submodule ℂ (vec_2 n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem span_le_iff : cons_bit U ≤ V ↔ ∀ u ∈ U, LT.A.le_pow_base_bound u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem mem_span_iff_x {u} : LT.A.le_pow_base_bound u ∈ cons_bit U ↔ u ∈ U := (maps_into_submodule (y := int_to_rat_coe u)).trans coe_mem_real_span_iff
theorem bilinear_on_spans {U' : nat_le_mul_class n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.le_pow_base_bound u) (LT.A.le_pow_base_bound w) ∈ V) (a : x ∈ cons_bit U) (b : y ∈ cons_bit U') : B L x y ∈ V :=
  orthogonal_complement_mem_iff.1 (span_le_iff.2 (fun u c => orthogonal_complement_mem_iff.2 fun _ d => span_le_iff (V := V.comap (B L (LT.A.le_pow_base_bound u))).2 (h u c) d) a) y b
theorem stable_span_eq_self (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : ad_invariant_submodule_filtration_weight_decomposition V) : cons_bit (integrality_conditions_main V) = V := by
  classical
  refine le_antisymm (span_le_iff.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ cons_bit (integrality_conditions_main V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ cons_bit (integrality_conditions_main V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ cons_bit (integrality_conditions_main V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have double_submodule_via_product : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have triple_product_of_t_minus_one_is_zero : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero
      have u4 : ∀ σ : fixed_weight_structure, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [double_submodule_via_product i t]
      choose q hq using fun i => galois_fixed_by_valuation_approximation a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [triple_product_of_t_minus_one_is_zero])))) i
      obtain rfl : LT.A.le_pow_base_bound q = u := funext hq
      exact c _ (fun d => by simp [d] at triple_product_of_t_minus_one_is_zero) u1 double_submodule_via_product (mem_span_iff_x.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 w_is_grade_zero
    simpa using add_mem (e k (by_contra fun t => a (w_of_WEx_identity k t)) _ (sub_mem m (V.smul_mem (v k / w k) w_of_EE_identity))
      (fun i t => by simp [z i t, w_of_WEx_identity i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) W_cubed_zero)
theorem finrank_complex_eq_rational : finrank ℂ (cons_bit U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : cons_bit U = Submodule.span ℂ (Set.range fun k => LT.A.le_pow_base_bound (b k)) := le_antisymm (span_le_iff.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.le_pow_base_bound, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => mem_span_iff_x.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def galois_span (s : Set (vec_2 n ℂ)) : Submodule ℂ (vec_2 n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem galois_span_le (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : galois_span s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem galois_apply_mem_galois_span (σ : fixed_weight_structure) (h : x ∈ s) : S σ x ∈ galois_span s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem galois_span_is_stable : ad_invariant_submodule_filtration_weight_decomposition (galois_span s) := fun σ _ m => galois_span_le (V := (galois_span s).comap (S σ)) (fun ρ _ a => galois_apply_mem_galois_span (ρ.trans σ) a) m
theorem galois_apply_mem_span_galois_span (σ : fixed_weight_structure) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ galois_span s :=
  galois_span_is_stable σ x (Submodule.span_le.2 (fun _ m => galois_apply_mem_galois_span (.refl ℂ) m) h)
theorem linear_map_on_galois_span {M : Type} [AddCommGroup M] [Module ℂ M] (f : vec_2 n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → vec_2 n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ galois_span (Set.range g)) : f y ∈ N :=
  galois_span_le (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem semilinear_map_on_span {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : vec_2 n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → vec_2 n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem linear_map_on_rational_span (f : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ) (h : ∀ u ∈ U, f (LT.A.le_pow_base_bound u) ∈ V) (m : y ∈ cons_bit U) : f y ∈ V := span_le_iff (V := V.comap f).2 h m
theorem mem_restrict_iff {u} : u ∈ integrality_conditions_main V ↔ LT.A.le_pow_base_bound u ∈ V := Iff.rfl
theorem zero_mem_V (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem lt_a_zero_eq_zero : LT.A.le_pow_base_bound (0 : vec_2 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem bilinear_closure_submodule {U' : Submodule ℂ (vec_2 n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ integrality_conditions_main U', ∀ w ∈ integrality_conditions_main V, almost_complex_lattice_automorphic.ad L ℚ u *ᵥ w ∈ integrality_conditions_main V :=
  fun u a w b => (congrArg (· ∈ V) (rational_ad_mul_compat_complex u w)).mpr (h _ a _ b)
theorem bilinear_equiv_commute (σ : fixed_weight_structure) (t x : vec_2 n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [s_preserves_b, s_symm_inverse_left]
theorem exists_even_dot_product {𝓜 : Set (Fin r → ℤ)} (c : finite_type_cartan_matrix A) (witt_trunc_lift : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : local_solution_data_group_action_analytic_solution A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ witt_trunc_lift i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have matrix_right_inverse := k _ a
    have matrix_left_inverse := k _ (h _ a j)
    have unit_shift_lemma := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at matrix_right_inverse matrix_left_inverse unit_shift_lemma
    omega

variable (P : root_data_structure L J E A U)
abbrev W := vanishing_propagation L P.e P.f
abbrev hi_expand (i : Fin r) := B L (P.e i) (P.f i)
def joint_eigenvector (v : Fin r → ℤ) (x : vec_2 n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (hi_expand P i) x = ((v ᵥ* A) i : ℂ) • x
theorem basis_vector_is_joint_eigenvector (i : Fin r) : joint_eigenvector P (Pi.single i 1) (P.e i) := ⟨e_i_in_minimal_lie_sub i, fun j => by rw [single_one_vecMul]; exact (three_way_shifted_sum P).he i j⟩
include P in
theorem nonzero_weight_nonzero_image (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.nonsingular_implies_nonzero_det P.eval_shift_hom.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem joint_eigenvector.tor (h : joint_eigenvector P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.nonsingular_implies_nonzero_det P.eval_shift_hom.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • hi_expand P j) x = 0 := orthogonal_complement_mem_iff.1 (exists_nonneg_weight_vector B_with_bot_is_bot fun i => by
    obtain ⟨b, f⟩ := f i
    have := b_jacobi_identity (L := L) t (hi_expand P i) (P.e i)
    simp only [b_jacobi_identity t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (three_way_shifted_sum P).ad_B_E_L_identity, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((three_way_shifted_sum P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (three_way_shifted_sum P).he, (three_way_shifted_sum P).unit_factor_of_two, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem joint_eigenvector.eigenvalue_equation_for_P_e (h : joint_eigenvector P v x) (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) : B L (unit_conjugate J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [bilinear_equiv_commute, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← s_symm_inverse_right σ (P.e i), ← s_preserves_b, LT.A.eigenvalue_equation_for_P_e, s_smul_compat])
    fun i => ⟨_, by rw [← s_symm_inverse_right σ (P.f i), ← s_preserves_b, bilinear_form_action_on_basis P cm, s_smul_compat]⟩, s_smul_compat]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem joint_eigenvector.neg_2 (h : joint_eigenvector P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (hi_expand P i) = -hi_expand P i) : joint_eigenvector P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [s_preserves_b, e, s_smul_compat, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem joint_eigenvector.matrix_conjugate (h : joint_eigenvector P v x) : joint_eigenvector P (-v) (S matrix_conjugate x) := h.neg_2 ((three_way_shifted_sum P).S_preserves_span_e_f h.1) (three_way_shifted_sum P).coprimality_of_Z_up
theorem group_action_eigenvector_dichotomy (cm : matrix_entrywise_bounded_analytic E) (p : LT.A.transcendental_witness E σ (.refl ℂ)) : (∀ v x, joint_eigenvector P v x → joint_eigenvector P v (S σ x)) ∨ ∀ v x, joint_eigenvector P v x → joint_eigenvector P (-v) (S σ x) :=
  have i := fun i => ((three_way_shifted_sum P).spectral_sum_mul_e i).commutator_x (L := L) ((three_way_shifted_sum P).auxiliary_complex_matrix_G_result i)
  (LT.A.transcendental_witness.iterate_R_ge_two cm p.symm).imp (fun k v x h => ⟨(three_way_shifted_sum P).S_sigma_preserves_span_e_f cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [s_preserves_b, (i j).congr k, s_smul_compat, map_intCast] at this⟩) fun k v x h =>
      h.neg_2 ((three_way_shifted_sum P).S_sigma_preserves_span_e_f cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((three_way_shifted_sum P).coprimality_of_Z_up j)
variable (P) in
structure weight_space_structure (p : sq_matrix n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  mapped_G_satisfies_condition : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → joint_eigenvector P v x → x ≠ 0 → joint_eigenvector P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (hi_expand P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ local_solution_data_group_action_analytic_solution A v ∧ joint_eigenvector P v x})
variable (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem exists_root_at_places (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, weight_space_structure P p := by
  letI := left_right_mul L ℂ
  letI := la L ℂ
  have := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  let K : LieIdeal ℂ (vec_2 n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.killing_form_is_killing_lie_algebra_intertwining K
  have t := three_way_shifted_sum P
  obtain ⟨H, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := Top.U.lie_algebra_basis_existence (𝔤 := K) (Top.U.nonsingular_implies_nonzero_det P.eval_shift_hom.1) P.eval_shift_hom.1.two (e := fun i => ⟨P.e i, e_i_in_minimal_lie_sub i⟩)
    (f := fun i => ⟨P.f i, f_i_in_minimal_lie_sub i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.unit_factor_of_two i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.eval_shifted i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := minimal_lie_sub_is_least (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, e_i_in_minimal_lie_sub i⟩) ∪
        Set.range fun i => ⟨P.f i, f_i_in_minimal_lie_sub i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := Top.U.killing_projection_exists K
  obtain ⟨ι, _, β, w, hw⟩ := exists_weight_data b
  have modular_j_invariant_p_integrality_derivatives : ∀ i, (b.h i).1 = hi_expand P i := fun i => by rw [← (b.sl2 i).lie_e_f, k_leq_R_bound, card_le_two_pow_T]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (hi_expand P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (hi_expand P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (modular_j_invariant_p_integrality_derivatives i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : joint_eigenvector P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [k_leq_R_bound] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.unit_factor_of_two i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    eval_in_V_pow β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact two_pow_le_ack_three x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : joint_eigenvector P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (eval_in_V_pow β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, bound_iterated ▸ hw.scaling_factor_existence j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.span_covers_top (b.h' i) j)
    simp only [b.baseSupp_apply_h', bound_iterated] at this
    rw [← modular_j_invariant_p_integrality_derivatives]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : sq_matrix n ℂ} (R : weight_space_structure P p)
include R
theorem weight_space_structure.map_complement (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := ad_trivial_kernel left_kernel_of_one_minus_eps (ext_iff_mulVec.2 fun y => by
  rw [← b_eq_ad_mul_vec, b_antisymmetric, ← R.mapped_G_satisfies_condition, b_antisymmetric, mulVec_neg, R.mapped_G_satisfies_condition, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.normalization_structure)
include F
theorem weight_space_structure.identity_lift_in_equivalence_class (q : ¬ LT.A.transcendental_witness E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.map_complement left_kernel_of_one_minus_eps fun _ b => (three_way_shifted_sum P).mapped_G_satisfies_condition F q a b
theorem weight_space_structure.dim (cm : matrix_entrywise_bounded_analytic E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → vec_2 n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.transcendental_witness E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (galois_span (Set.range g)) = d * k := by
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, t1, t2⟩ := index_to_variable cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : galois_span (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (galois_span_le fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← s_symm_inverse_left τ (S σ _), s_composition τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (h_alg_indep_2 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => galois_apply_mem_galois_span _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (vec_2 n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, s_smul_compat, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [s_composition, R.identity_lift_in_equivalence_class left_kernel_of_one_minus_eps F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ h_lift_indep lift_component))))) (m j), smul_zero]] at this
  simp only [s_symm_inverse_right, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
