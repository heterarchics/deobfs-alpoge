import Proofs.valuation_filtered_subgroups

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data map_int_to_rat le_pow_base_bound)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} (ρ : triangular_group_structure D 𝔱) {p d M : ℕ} {v : transcendental_witness p} {β δ η : sq_matrix D.n ℚ}
theorem ad_L_omega_commutes_with_element (x : vec_2 D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.exists_commute.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem matrix_power_eigenvalue_eigenvalue_valuation_filtration {A : sq_matrix D.n ℂ} {x : vec_2 D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (vec_2 D.n ℂ)) (A : sq_matrix D.n ℂ) (W : Submodule ℂ (vec_2 D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem map_commutes_scalar_mult (α : sq_matrix D.n ℚ) (x) : unit_conjugate (int_to_rat_coe (α *ᵥ x)) = le_pow_base_bound α *ᵥ unit_conjugate (int_to_rat_coe x) := (congrArg unit_conjugate (coe_matrix_vecMul_commute α x)).symm.trans (linear_map_norm_smul α _)
theorem map_commutes_smul_eigenvalue_valuation_filtration (t : ℚ) (x : sq_matrix D.n ℚ) : le_pow_base_bound (t • x) = (t : ℂ) • le_pow_base_bound x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem three_way_shifted_sum {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem scalar_multiple_in_subring_valuation (hp : p.Prime) (c : d.Coprime p) (h : multiplier_structure D D (d * p) β) : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • le_pow_base_bound β) := by
  have := (integral_element_in_subring_factorization_bound_matrix_iterates h).smul (coprime_inverse_in_valuation_ring (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (coprime_inverse_in_valuation_ring (v := v) hp c).1] at this
theorem eigenvalue_existence_with_product_condition (hk : multiplier_structure D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, le_pow_base_bound δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, le_pow_base_bound δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (map_commutes_scalar_mult δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using fixed_weight_structure.group_element_eigenvalue ρ.wt (weight_and_action hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := ad_skew_orthogonality (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((weight_and_action hk).transpose_relation (unit_mul_inv_eq_one_sieve_and_relation_foundation hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem valuation_of_eigenvalue {σ} {x : _ → ℂ} (h : toroidal_decomposition_data v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, le_pow_base_bound δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem eigenvalue_not_root_of_unity {σ} {x : _ → ℂ} (h : toroidal_decomposition_data v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, le_pow_base_bound δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', valuation_of_eigenvalue ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem e_sigma_one_is_eigenvalue (σ) : centralizing_element 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, coe_mem_real_span m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (fixed_weight_structure.eigenvector_coord_zero ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem no_trivial_eigenvalue_contradiction (sc_inv_lam_pow_c : D.stewart_theorem_identity ⊤ D.y₀) {ι : Type} (g : ι → sq_matrix D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, le_pow_base_bound (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : sq_matrix D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.exists_commute.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (le_pow_base_bound (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : nat_le_mul_class D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : vec_2 D.n ℚ, unit_conjugate (int_to_rat_coe y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ unit_conjugate (int_to_rat_coe y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = unit_conjugate (int_to_rat_coe (Pi.single j 1 : vec_2 D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (le_pow_base_bound (g i) - 1) *ᵥ z ∈ cons_bit U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : le_pow_base_bound (g i - 1) = le_pow_base_bound (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ one_integral_extension_automorphism)
    rw [b, ← q, ← map_commutes_scalar_mult]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [map_commutes_scalar_mult, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.exists_commute.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := sc_inv_lam_pow_c.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (unit_conjugate (int_to_rat_coe y)) *ᵥ z, ?_⟩
    rw [map_commutes_scalar_mult, ← f, show le_pow_base_bound (ad D.L ℚ y) = _ from map_ad_map (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, ad_L_omega_commutes_with_element, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • unit_conjugate D.y₀)) (cons_bit U) (fun ⟨σ, a⟩ => by
      rw [ρ.specialized_chart_implication, ad_finset_sum, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (unit_conjugate z)
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding] at this
    exact toR_mem_span_toR.2 fun φ => lie_algebra_galois_descent.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using fixed_weight_structure.span_covers_top ρ.e eΩ z (τ, 0)
theorem commute_on_span_extension {S : Set (sq_matrix D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : sq_matrix D.n ℂ} {h : vec_2 D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ le_pow_base_bound s *ᵥ h = le_pow_base_bound s *ᵥ h) (x : vec_2 D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ le_pow_base_bound s *ᵥ h = le_pow_base_bound s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show le_pow_base_bound (x + y) = le_pow_base_bound x + le_pow_base_bound y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [map_commutes_smul_eigenvalue_valuation_filtration, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← zeta_first_n_coords, show map_int_to_rat (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem predicate_monotone_in_radius_v2 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : multiplier_structure D D p β) (h : power_equivalence_condition D r M η)
    (m : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (β * η * β⁻¹))) : power_equivalence_condition D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, bound_iterated, -, -, ⟨B, k_leq_R_bound⟩, B', card_le_two_pow_T⟩ := iff_integral_extension_automorphism.1 b
  obtain ⟨M0, Mi⟩ := coprime_inverse_in_valuation_ring (v := v) hp c
  have good_point_struct : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := cauchy_seq_rat_is_int (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.sub_2 .one_2).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, k_leq_R_bound, card_le_two_pow_T, (eq_inv_smul_iff₀ good_point_struct).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, bound_iterated]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ good_point_struct]⟩
  obtain ⟨_, _, a⟩ := equiv_implies_power_multiple (norm_one_integral_extension_automorphism ▸ q : Eqv r M _ (map_int_to_rat 1))
  exact ⟨power_preserves_relation hr (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 b h) (inv_integral_extension_automorphism b)) a, q⟩
def intertwines_ad (v : transcendental_witness p) (σ : Fin ρ.r) (β : sq_matrix D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ multiplier_structure D D (d * p) β) ∧
  matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound β) ∧ ¬ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β)
variable (k : (transpose_relation D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem inverse_det_in_subring (h : multiplier_structure D D d β) (m : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β)) : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β⁻¹) :=
  derivation_vanishes_on_k0 k (adjugate_relation_inverse h ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun i j => m j i) lattice_matrix_times_element_integral)
theorem subring_membership_via_conjugation (h : multiplier_structure D D d β) (m : ∀ i, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β⁻¹ * le_pow_base_bound (ad D.L ℚ (Pi.single i 1)) * le_pow_base_bound β)) : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β) := by
  refine hom_inverse_involutive h ▸ inverse_det_in_subring k (inv_integral_extension_automorphism h) (derivation_vanishes_on_k0 k fun i j => ?_)
  have e := m j
  rw [show le_pow_base_bound (ad D.L ℚ _) = _ from map_ad_map (Rat.castHom ℂ) _, ← (weight_and_action (inv_integral_extension_automorphism h)).ad_linear_expansion (norm_of_unit_mul_inv_eq_one h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (transpose_relation D.L ℂ * le_pow_base_bound β⁻¹) i j = Pi.single i 1 ⬝ᵥ transpose_relation D.L ℂ *ᵥ le_pow_base_bound β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], ad_trace_bilinear_form]
  refine sum_mem fun y _ => (matrix_entries_in_subring_factorization_bound_matrix_iterates.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem finsupp_of_tuple (trace_norm_lt_one_implies_x_small : modular_bilinear_vanishing) (abs_le_one_cases : isotropic_subspace_structure) {E E' : sq_matrix D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (h_mul_decompose : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E) (a' : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (vec_2 D.n (ZMod p))) (local_chart_structure_nonvanishing_interpolation : sq_matrix D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, intertwines_ad ρ v σ β → ∃ s ∈ S, local_chart_structure_nonvanishing_interpolation β s) ∧ ∀ β β' s, local_chart_structure_nonvanishing_interpolation β s → local_chart_structure_nonvanishing_interpolation β' s → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_subring_membership_iff i a a').1 (h_mul_decompose ▸ zeta_first_n_coords ρ.ω ▸ int_matrix_entries_integral ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using submatrix_2 m h
  have := Fact.mk hp
  have := weighted_trace (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : sq_matrix D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : sq_matrix D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_mul_decompose.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have determinant_nat_abs : ∀ (R : Type) [CommRing R], (transpose_relation D.L R).det = (transpose_relation D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := eigenvalue_submodule_bound ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.exists_commute.1.ne n)) (u _ _) ((residue_zero_iff_valuation_lt_one_etale_ring_hom (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (representation_transpose_commute ρ _) (fun z => nu (M_nonsingular D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((determinant_nat_abs _).symm.trans z)
      rw [determinant_nat_abs, e, Int.cast_mul, Int.cast_natCast]; exact submatrix_2 (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := abs_le_one_cases _ p _ W p2 ad_trace_form_symmetric w_of_EE_identity w_of_WEx_identity
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have real_inner_product_compatibility : ∀ {B B' : sq_matrix D.n ℤ} {β β'} {d d' : ℕ}, map_int_to_rat B = ((d * p : ℕ) : ℚ) • β → map_int_to_rat B' = ((d' * p : ℕ) : ℚ) • β' →
      map_int_to_rat (Bᵀ * transpose_relation D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * transpose_relation D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat Bᵀ = (map_int_to_rat B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ multiplier_structure D D (d * p) β ∧ ∃ B, map_int_to_rat B = ((d * p : ℕ) : ℚ) • β ∧ congruent_mod_n (p ^ 2) (Bᵀ * transpose_relation D.L ℤ * B) 0 ∧
    ∃ u : vec_2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, bound_iterated, k_leq_R_bound, -, ⟨B, eB⟩, -⟩ := iff_integral_extension_automorphism.1 b
    have o : Bᵀ * transpose_relation D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • transpose_relation D.L ℤ := norm_injective (by
      rw [real_inner_product_compatibility eB eB, L.parabolic_automorphism_structure.transpose_relation k_leq_R_bound.1 bound_iterated, coe_int_smul_compat, coe_int_smul_compat]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ transpose_relation D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, transpose_relation, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have inverse_twelve_k_sq : B.map Int.cast = (p : ℂ) • (d : ℂ) • le_pow_base_bound β := (zeta_first_n_coords B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have scaled_card_term : ∀ j, x j ∈ W := fun j => W_cubed_zero _ (funext fun y => by
      have := (residue_zero_iff_valuation_lt_one_etale_ring_hom ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : sq_matrix D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound β : sq_matrix D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← inverse_twelve_k_sq, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (submatrix_2 (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (coprime_inverse_in_valuation_ring (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * le_pow_base_bound β y j) by simpa [e] using congrFun₂ inverse_twelve_k_sq y j),
        inv_mul_cancel_left₀ (coprime_inverse_in_valuation_ring (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (scaled_card_term j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (scaled_card_term j) _ (scaled_card_term j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * transpose_relation D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', weighted_homog_coeff_homogeneous, -, B', e', b'⟩
  choose Z z using trace_norm_lt_one_implies_x_small _ p _ B B' s hp p2 ad_trace_form_symmetric (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : map_int_to_rat (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * transpose_relation D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (real_inner_product_compatibility e e') x y))
  refine derivation_vanishes_on_k0 k ?_
  obtain ⟨d0, d1⟩ := coprime_inverse_in_valuation_ring (v := v) hp (co.mul_left weighted_homog_coeff_homogeneous)
  have := (int_matrix_entries_integral (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, map_commutes_smul_eigenvalue_valuation_filtration, Rat.cast_natCast, inv_smul_smul₀ d0, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, show le_pow_base_bound (transpose_relation D.L ℚ) = transpose_relation D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show le_pow_base_bound βᵀ = (le_pow_base_bound β)ᵀ from rfl, ← adjugate_relation_inverse h, mul_assoc, ← mul_integral_extension_automorphism_4] at this

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
