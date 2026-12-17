import Mathlib
import Proofs.adjoint_trace_form

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Module

def matrix_lie_algebra_type {n : ℕ} (_ : structure_alt_jac n) : Type := Fin n → ℝ

section
variable {n : ℕ} (L : structure_alt_jac n)

instance : AddCommGroup (matrix_lie_algebra_type L) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
instance : Module ℝ (matrix_lie_algebra_type L) := inferInstanceAs (Module ℝ (Fin n → ℝ))
instance : Module.Finite ℝ (matrix_lie_algebra_type L) := inferInstanceAs (Module.Finite ℝ (Fin n → ℝ))
instance : LieRing (matrix_lie_algebra_type L) where
  bracket u v := (ad L ℝ u *ᵥ v : Fin n → ℝ)
  add_lie u v w := (congrArg (· *ᵥ (w : Fin n → ℝ)) (almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants (L := L) (R := ℝ) u v)).trans
    (Matrix.add_mulVec _ _ _)
  lie_add u v w := Matrix.mulVec_add _ _ _
  lie_self u := almost_complex_lattice_automorphic.L.ad_self_zero (L := L) (R := ℝ) u
  leibniz_lie u v w := almost_complex_lattice_automorphic.L.twisted_discriminant (L := L) u v w
instance : LieAlgebra ℝ (matrix_lie_algebra_type L) where
  lie_smul c u v := Matrix.mulVec_smul _ _ _

theorem matrix_lie_bracket_eq_mulVec (u v : matrix_lie_algebra_type L) : ⁅u, v⁆ = (ad L ℝ u *ᵥ v : Fin n → ℝ) := rfl

theorem matrix_ad_pow_eq_mulVec_pow (u v : matrix_lie_algebra_type L) (k : ℕ) :
    ((LieAlgebra.ad ℝ (matrix_lie_algebra_type L) u) ^ k) v = ((ad L ℝ u) ^ k *ᵥ v : Fin n → ℝ) := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact (Matrix.one_mulVec _).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show ad L ℝ u *ᵥ (ad L ℝ u ^ k *ᵥ v) = _
    rw [pow_succ']
    exact Matrix.mulVec_mulVec _ _ _

theorem matrix_ad_eq_toLin (u : matrix_lie_algebra_type L) :
    (LieAlgebra.ad ℝ (matrix_lie_algebra_type L) u : Module.End ℝ (matrix_lie_algebra_type L)) = Matrix.toLin' (ad L ℝ u) := by
  ext v
  rfl

theorem engel_subalgebra_dim_eq_charpoly_trailing_degree (u : matrix_lie_algebra_type L) :
    finrank ℝ (LieSubalgebra.engel ℝ u) = (ad L ℝ u).charpoly.natTrailingDegree := by
  calc finrank ℝ (LieSubalgebra.engel ℝ u)
      = finrank ℝ ((LieAlgebra.ad ℝ (matrix_lie_algebra_type L) u).maxGenEigenspace 0) := rfl
    _ = (LieAlgebra.ad ℝ (matrix_lie_algebra_type L) u).charpoly.natTrailingDegree :=
        LinearMap.finrank_maxGenEigenspace_zero_eq _
    _ = (Matrix.toLin' (ad L ℝ u)).charpoly.natTrailingDegree :=
        congrArg (fun f => LinearMap.charpoly f |>.natTrailingDegree) (matrix_ad_eq_toLin L u)
    _ = (ad L ℝ u).charpoly.natTrailingDegree := congrArg Polynomial.natTrailingDegree (Matrix.charpoly_toLin' _)

theorem matrix_cube_neg_self_odd_power {A : sq_matrix n ℝ} (h : A ^ 3 = -A) (m : ℕ) : A ^ (2 * m + 1) = (-1 : ℝ) ^ m • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, ih, smul_mul_assoc, (pow_succ' A 2).symm, h, pow_succ]
    simp [smul_neg, neg_smul, mul_comm]

theorem matrix_cube_neg_self_kernel_descent {A : sq_matrix n ℝ} (h : A ^ 3 = -A) {v : vec_2 n ℝ} {k : ℕ} (hk : A ^ k *ᵥ v = 0) : A *ᵥ v = 0 := by
  have e : A ^ (2 * k + 1) *ᵥ v = 0 := by
    rw [show 2 * k + 1 = (k + 1) + k by ring, pow_add, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
  rw [matrix_cube_neg_self_odd_power h, Matrix.smul_mulVec] at e
  exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ (by norm_num))

theorem engel_maximality_implies_annihilation (t x : vec_2 n ℝ) (htx : ad L ℝ t *ᵥ x = 0) (hx : ad L ℝ x ^ 3 = -ad L ℝ x)
    (exists_orthogonal_nilpotent_element : ∀ a b : ℝ, (ad L ℝ t).charpoly.natTrailingDegree ≤ (ad L ℝ (a • t + b • x)).charpoly.natTrailingDegree)
    (v : vec_2 n ℝ) (boolean_component_weight : ad L ℝ t *ᵥ v = 0) : ad L ℝ x *ᵥ v = 0 := by
  let t' : matrix_lie_algebra_type L := t
  let x' : matrix_lie_algebra_type L := x
  have hxt : ⁅x', t'⁆ = 0 := by rw [← lie_skew]; show -(ad L ℝ t *ᵥ x) = 0; rw [htx, neg_zero]
  have h_aeval_ne_zero_5 : ⁅t', x'⁆ = 0 := htx
  let U : LieSubalgebra ℝ (matrix_lie_algebra_type L) :=
    { (Submodule.span ℝ {t', x'} : Submodule ℝ (matrix_lie_algebra_type L)) with
      lie_mem' := by
        intro u w hu hw
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hw
        have : ⁅a • t' + b • x', c • t' + d • x'⁆ = 0 := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxt, h_aeval_ne_zero_5, smul_zero, add_zero]
        rw [this]
        exact Submodule.zero_mem _ }
  have mU : ∀ a b : ℝ, a • t' + b • x' ∈ U := fun a b => Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have trans_basis_subset : t' ∈ U := by simpa using mU 1 0
  have xU : x' ∈ U := by simpa using mU 0 1
  have hLK : finrank ℝ (matrix_lie_algebra_type L) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact (Cardinal.nat_lt_continuum _).le
  have hle : U ≤ LieSubalgebra.engel ℝ t' := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [LieSubalgebra.mem_engel_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, LieAlgebra.ad_apply]
    simp only [lie_add, lie_smul, lie_self, h_aeval_ne_zero_5, smul_zero, add_zero]
  have hbot := LieAlgebra.engel_isBot_of_isMin hLK U ⟨LieSubalgebra.engel ℝ t', t', trans_basis_subset, rfl⟩ hle (by
    rintro ⟨_, y, hy, rfl⟩ h_place_attained
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have h1 : LieSubalgebra.engel ℝ (a • t' + b • x') ≤ LieSubalgebra.engel ℝ t' := h_place_attained
    have h2 : finrank ℝ (LieSubalgebra.engel ℝ t') ≤ finrank ℝ (LieSubalgebra.engel ℝ (a • t' + b • x')) := by
      rw [engel_subalgebra_dim_eq_charpoly_trailing_degree, engel_subalgebra_dim_eq_charpoly_trailing_degree]
      exact exists_orthogonal_nilpotent_element a b
    have : (LieSubalgebra.engel ℝ (a • t' + b • x')).toSubmodule = (LieSubalgebra.engel ℝ t').toSubmodule :=
      Submodule.eq_of_le_of_finrank_le h1 h2
    show LieSubalgebra.engel ℝ t' ≤ LieSubalgebra.engel ℝ (a • t' + b • x')
    exact ((LieSubalgebra.toSubmodule_inj _ _).1 this).ge)
  have hv' : (show matrix_lie_algebra_type L from v) ∈ LieSubalgebra.engel ℝ t' :=
    (LieSubalgebra.mem_engel_iff ℝ t' _).2 ⟨1, by rw [pow_one]; exact boolean_component_weight⟩
  have := hbot ⟨LieSubalgebra.engel ℝ x', x', xU, rfl⟩ hv'
  obtain ⟨k, hk⟩ := (LieSubalgebra.mem_engel_iff ℝ x' _).1 this
  rw [matrix_ad_pow_eq_mulVec_pow] at hk
  exact matrix_cube_neg_self_kernel_descent hx hk

end

noncomputable def charpoly_coeff_of_ad {n : ℕ} (L : structure_alt_jac n) (j : ℕ) : MvPolynomial (Fin n) ℚ :=
  (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i)).charpoly.coeff j

theorem ad_map_ring_hom_lie_adjugation_intertwining_3 {n : ℕ} (L : structure_alt_jac n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply]

theorem aeval_charpoly_coeff_ad {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (j : ℕ) (y : Fin n → K) :
    MvPolynomial.aeval y (charpoly_coeff_of_ad L j) = (ad L K y).charpoly.coeff j := by
  have e := Matrix.charpoly_map (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i))
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom
  rw [ad_map_ring_hom_lie_adjugation_intertwining_3] at e
  have e2 : ((MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom ∘ fun i => MvPolynomial.X i) = y := by
    funext i
    simp
  rw [e2] at e
  rw [e, Polynomial.coeff_map]
  rfl

theorem eval_vanishes_on_real_span {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ a ∈ V, MvPolynomial.eval a P = 0) (y : Fin n → ℝ)
    (hy : y ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ)))) :
    MvPolynomial.aeval y P = 0 := by
  classical
  let d := Module.finrank ℚ V
  let b := Module.finBasis ℚ V
  let v : Fin d → Fin n → ℚ := fun k => (b k : Fin n → ℚ)
  let Q : MvPolynomial (Fin d) ℚ := MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k) P
  have hQ : ∀ (K : Type) [Field K] [CharZero K] (s : Fin d → K),
      MvPolynomial.aeval s Q = MvPolynomial.aeval (fun i => ∑ k, s k * (v k i : K)) P := by
    intro K _ _ s
    simp only [Q]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hf : (fun i => (MvPolynomial.aeval s) (∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k)) =
        fun i => ∑ k, s k * (v k i : K) := by
      funext i
      simp [map_sum, mul_comm]
    rw [hf]
  have Q_nonneg_diagonal : Q = 0 := by
    apply MvPolynomial.funext
    intro s
    have := hQ ℚ s
    simp only [MvPolynomial.coe_aeval_eq_eval, map_zero] at this ⊢
    rw [show MvPolynomial.eval s Q = MvPolynomial.aeval s Q from rfl, this]
    refine h _ ?_
    have : (fun i => ∑ k, s k * (v k i : ℚ)) = ((∑ k, s k • b k : V) : Fin n → ℚ) := by
      funext i
      simp [v, Finset.sum_apply]
    simp only [Rat.cast_id]
    rw [this]
    exact Submodule.coe_mem _
  have h_deformation : Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ))) ≤
      Submodule.span ℝ (Set.range fun k i => (v k i : ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have e := b.sum_repr ⟨a, ha⟩
    have e' : a = ∑ k, (b.repr ⟨a, ha⟩ k) • v k := by
      have := congrArg Subtype.val e
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e']
    have : (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) = ∑ k, ((b.repr ⟨a, ha⟩ k : ℚ) : ℝ) • fun i => (v k i : ℝ) := by
      funext i
      simp [Finset.sum_apply]
    show (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h_deformation hy)
  have := hQ ℝ s
  rw [Q_nonneg_diagonal, map_zero] at this
  rw [← hs]
  have g_inverse_lipschitz : (∑ k, s k • fun i => (v k i : ℝ)) = fun i => ∑ k, s k * (v k i : ℝ) := by
    funext i
    simp [Finset.sum_apply]
  rw [g_inverse_lipschitz]
  exact this.symm

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
