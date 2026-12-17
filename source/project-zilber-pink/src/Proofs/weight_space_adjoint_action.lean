import Proofs.valuation_filtration_conjugation
import Proofs.lie_algebra_join_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.matrix_valuation_torsion
open Matrix Finset p_adic_norm_denominator_and_twist_reduction valuation_filtration_and_conjugate_bounds almost_complex_lattice_automorphic.L
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {a y : vec_2 n K} {c : ℕ} {i : ℤ}
theorem mem_wt_iff_eigenvalue : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem weight_space_determination_of_homomorphism (z : bounded_representation_data L c a) {M : Type} [AddCommGroup M] {f g : vec_2 n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : vec_2 n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem max_bound_bounded_arithmetic_instances_3_2 {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem ad_eigenvalue_determines_matrix (z : bounded_representation_data L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := max_bound_bounded_arithmetic_instances_3_2 fun _ => weight_space_determination_of_homomorphism z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem weight_space_equiv_under_reindex {A : sq_matrix n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := mem_wt_iff_eigenvalue.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, mem_wt_iff_eigenvalue.1 m, mulVec_smul])
theorem commuting_operator_commutation (z : bounded_representation_data L c a) {g A : sq_matrix n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := ad_eigenvalue_determines_matrix z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (weight_space_equiv_under_reindex h m), mulVec_smul]
theorem central_matrix_ad_action {e : sq_matrix n K} (h : e ∈ exists_commute L K) (a : vec_2 n K) : ad L K (e *ᵥ a) = e * ad L K a := max_bound_bounded_arithmetic_instances_3_2 fun j => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T)
theorem ad_action_decomposition_via_roberts (h : a ∈ T) (y : vec_2 n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.span_covers_top a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.span_covers_top a h).2 j).1, smul_comm]
theorem weight_space_projection_eigenvalue_constraint (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((ad_action_decomposition_via_roberts R h y).symm.trans (mem_wt_iff_eigenvalue.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.existence_of_commuting_projection j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.existence_of_commuting_projection k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem scalar_bounded_by_weight_bound (h : a ∈ T) (z : bounded_representation_data L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.existence_of_commuting_projection j).1 (by
  rw [← (R.existence_of_commuting_projection j).2.1, ad_eigenvalue_determines_matrix z (B := 0) fun i b y m => ((weight_space_projection_eigenvalue_constraint R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : structure_alt_jac n} {a : vec_2 n ℂ} {c : ℕ} {u u' : ℂ} {g g' : sq_matrix n ℂ}
theorem co_mul_vanishing (h : derivation_basis_structure L a u g) (h' : derivation_basis_structure L a u' g') : derivation_basis_structure L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem co_gaussian_formula (z : bounded_representation_data L c a) (h : derivation_basis_structure L a u g) (h' : derivation_basis_structure L a u g') : g = g' := ad_eigenvalue_determines_matrix z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem torsor_nonzero_integral (z : bounded_representation_data L c a) (u0 : u ≠ 0) (h : derivation_basis_structure L a u g) : parabolic_automorphism_structure L g := fun x =>
  weight_space_determination_of_homomorphism z (f := (AddMonoidHom.mulLeft g).comp (ad_linear_map_simultaneous_diagonalization_lie L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => ad_eigenvalue_determines_matrix z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (mem_wt_iff_eigenvalue.2 (by
        rw [twisted_discriminant, mem_wt_iff_eigenvalue.1 m, mem_wt_iff_eigenvalue.1 m', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', ad_smul_linear_bilinear_symplectic_bounds,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem valuation_power_bound_matrix_valuation_torsion (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.le_add_dup _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem valuation_near_one_power (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.le_add_dup _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.le_add_dup _ _).trans (max_le h a)))
theorem valuation_integer_power_near_one (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ valuation_near_one_power v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact valuation_near_one_power v r1 b m
variable (pl : uniform_bounded_prime_existence) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem integral_val_bound (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem valuation_bound_of_mapped_matrix {a b : Type} {A : Matrix a b ℂ} (h : is_integer_matrix_shimura_heights_and_zariski_topology q A) : lifting_condition_integrality_embedding_bounded v (v.ν q)⁻¹ (A.map σ) := fun i j => integral_val_bound v pl q0 σ (h i j)
theorem lam_ge_1 : 1 ≤ (v.ν q)⁻¹ := by simpa using integral_val_bound v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : uniform_bounded_prime_existence) {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {δ : sq_matrix D.n ℚ} {R : weight_space_structure D.L (cons_bit 𝔱)} {L : vector_field_and_frame_conditions} {q q₁ c : ℕ}
    (scaling_factor_existence : triangular_group_structure x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : vec_2 D.n ℂ} (h : a ∈ cons_bit 𝔱)
    (z : bounded_representation_data D.L c a) : ∃ g : ℂ → sq_matrix D.n ℂ, ∀ u, u ≠ 0 → derivation_basis_structure D.L a u (g u) ∧ (∀ s ∈ cons_bit 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, structure_morphism_data F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → matrix_entries_in_field_weight_decomposition_proximity F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → lifting_condition_integrality_embedding_bounded v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k matrix_right_inverse matrix_left_inverse using scalar_bounded_by_weight_bound R h z
  have co : ∀ u, derivation_basis_structure D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases weight_space_projection_eigenvalue_constraint R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((matrix_left_inverse j).symm.trans e)]
    have e' := (mem_wt_iff_eigenvalue.1 m).symm.trans (ad_action_decomposition_via_roberts R h y)
    simp only [matrix_left_inverse, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.existence_of_commuting_projection j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => analytic_matrix_implicit_function.hermitian_element_in_field scaling_factor_existence.pt.2.2 t r ?_ ?_⟩, fun v σ r height_zero_real b i j => ?_⟩⟩
  · have e := co_gaussian_formula z (co_mul_vanishing (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨torsor_nonzero_integral z u0 (co _), torsor_nonzero_integral z (inv_ne_zero u0) (co _)⟩,
      bottom_iff_le_closure.2 fun w m => commuting_operator_commutation z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((scaling_factor_existence.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.star_pair_index := fun l => R.inj _ _ fun s m => by rw [((R.span_covers_top s m).2 _).2, ((R.span_covers_top s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (scaling_factor_existence.pr l).2.2.2.2.1, show k (R.star_pair_index l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← matrix_left_inverse, ← matrix_left_inverse, ((R.span_covers_top a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact sum_bounded_by _ (mul_nonneg height_zero_real (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (matrix_right_inverse l)) (valuation_bound_of_mapped_matrix v pl q0 σ (zmultiples_of_dvd (scaling_factor_existence.pr l).2.1 d) i j) (v.ν.nonneg _) height_zero_real)
section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) {m : Type}
theorem reduction_idempotent {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (map_ofReal_formula A).map σ = map_ofReal_formula A := ext fun _ _ => map_ratCast σ _
theorem mapMatrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : map_ofReal_formula (A * B) = map_ofReal_formula A * map_ofReal_formula B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem rational_matrix_map_one {n : ℕ} : map_ofReal_formula (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_decomposition_sum (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem ring_hom_coeq_embedding {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * map_ofReal_formula A = b.J' * map_ofReal_formula B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((matrix_decomposition_sum b (map_ofReal_formula A)).trans ((sum_congr rfl fun σ _ => by
    rw [← reduction_idempotent A σ, ← reduction_idempotent B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (matrix_decomposition_sum b (map_ofReal_formula B)).symm))
theorem J_prime_map_identity : b.J' * map_ofReal_formula (matrix_int_cast ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.pair_element.2.2.2.1
  simp only [← Matrix.mul_assoc, b.pair_element.1, b.pair_element.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem ad_intertwines_under_J_prime (e : ε ∈ exists_commute D.L ℂ) (y : vec_2 D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((central_matrix_ad_action b.pair_element.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.pair_element.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.pair_element.1, b.pair_element.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.pair_element.2.2.1]
theorem swap_flag {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem swap_sum_components (pl : uniform_bounded_prime_existence) {l : e7_structure} (v : transcendental_witness l) {r : ℝ} (height_zero_real : 0 ≤ r) {X : sq_matrix D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : sq_matrix D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ lifting_condition_integrality_embedding_bounded v.toVal r (Y - 1)) : lifting_condition_integrality_embedding_bounded (p_adic_val l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : lifting_condition_integrality_embedding_bounded v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [matrix_decomposition_sum b (_ - 1), Matrix.sum_apply]
    refine sum_bounded_by _ (by positivity) fun σ _ => (valuation_bound_of_mapped_matrix _ pl b.quarter_min.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (valuation_bound_of_mapped_matrix _ pl b.quarter_min.2.1 σ b.rat.2.2.2.1) height_zero_real p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (valuation_rank_monotone this (le_max_left _ _)).add (valuation_rank_monotone identity_matrix_degree_zero (le_max_right _ _)) i j)
end
end almost_complex_lattice_automorphic.weight_decomposition_proximity.matrix_valuation_torsion
