import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

lemma intertwining_map_power {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] V} {g : W →ₗ[K] W} {π : V →ₗ[K] W} (h : π ∘ₗ f = g ∘ₗ π) (k : ℕ) :
    π ∘ₗ (f ^ k) = (g ^ k) ∘ₗ π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext v
    have e1 := LinearMap.congr_fun ih (f v)
    have e2 := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e1 e2 ⊢
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, e1, e2]

lemma max_gen_eigenspace_kernel_characterization {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (μ : K) (k : ℕ) (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  apply le_antisymm
  · rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
    intro v boolean_component_weight
    rw [LinearMap.mem_ker] at boolean_component_weight ⊢
    rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, boolean_component_weight, map_zero]
  · intro v boolean_component_weight
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, boolean_component_weight⟩

lemma ker_dim_eq_cokernel_dim {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

theorem charpoly_divides_under_surjection_root_height_bounds_3 [IsAlgClosed K] {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : π ∘ₗ f = g ∘ₗ π) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [max_gen_eigenspace_kernel_characterization f μ k (Nat.le_add_right _ _),
    max_gen_eigenspace_kernel_characterization g μ k (Nat.le_add_left _ _),
    ker_dim_eq_cokernel_dim, ker_dim_eq_cokernel_dim]
  have h1 : π ∘ₗ (f - μ • 1) = (g - μ • 1) ∘ₗ π := by
    ext v
    have e := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e
    simp [e]
  have hc := intertwining_map_power h1 k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := (LinearMap.range ((f - μ • 1) ^ k)).mapQ (LinearMap.range ((g - μ • 1) ^ k)) π ?_) ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨π v, ?_⟩
    have e := LinearMap.congr_fun hc v
    simp only [LinearMap.comp_apply] at e
    exact e.symm
  · intro w
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

def multiplication_by_X_endomorphism (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] :
    Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

lemma mul_X_acts_as_smul {V : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] (v : V) :
    multiplication_by_X_endomorphism K V v = (X : K[X]) • v := rfl

lemma charpoly_invariant_under_KX_iso {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W] [Module K W] [IsScalarTower K K[X] W]
    [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) : (multiplication_by_X_endomorphism K W).charpoly = (multiplication_by_X_endomorphism K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (multiplication_by_X_endomorphism K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, mul_X_acts_as_smul]

lemma charpoly_quotient_by_principal_ideal (d : K[X]) (hd : d ≠ 0) [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (multiplication_by_X_endomorphism K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : multiplication_by_X_endomorphism K (K[X] ⧸ Ideal.span {d}) = Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    show (X : K[X]) • Ideal.Quotient.mk (Ideal.span {d}) q =
      Ideal.Quotient.mk (Ideal.span {d}) X * Ideal.Quotient.mk (Ideal.span {d}) q
    rw [← map_mul]
    rfl
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

lemma charpoly_eq_product_of_principal_ideals (n : ℕ) (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (multiplication_by_X_endomorphism K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly = ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [charpoly_invariant_under_KX_iso (Fin.consLinearEquiv K[X] (fun i => K[X] ⧸ Ideal.span {d i}))]
    have H_product_rule : multiplication_by_X_endomorphism K ((K[X] ⧸ Ideal.span {d 0}) × ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (multiplication_by_X_endomorphism K _).prodMap (multiplication_by_X_endomorphism K _) := LinearMap.ext fun _ => rfl
    rw [H_product_rule, LinearMap.charpoly_prodMap, charpoly_quotient_by_principal_ideal _ (hd 0),
      ih (fun i => d i.succ) (fun i => hd i.succ), Fin.prod_univ_succ]

lemma smith_coeffs_associated_to_norm {R S : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] {n : ℕ} (b : Module.Basis (Fin n) R S) {x : S} (hx : x ≠ 0)
    (hI : Ideal.span {x} ≠ ⊥) :
    Associated (∏ i, Ideal.smithCoeffs b (Ideal.span {x}) hI i) (Algebra.norm R x) := by
  classical
  set I := Ideal.span {x}
  let bool_flag_fin4 := I.ringBasis b hI
  let block_extract_lower_right := I.selfBasis b hI
  let φ : S →ₗ[R] I :=
    { toFun := fun s => ⟨x * s, I.mul_mem_right s (Ideal.mem_span_singleton_self x)⟩
      map_add' := fun s t => Subtype.ext (mul_add x s t)
      map_smul' := fun r s => Subtype.ext (mul_smul_comm r x s) }
  let ι : I →ₗ[R] S :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst => mul_left_cancel₀ hx (congrArg Subtype.val hst), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext (mul_comm x a)⟩
  let ψ := LinearEquiv.ofBijective φ hφ
  have h_lmul_eq_comp : Algebra.lmul R S x = ι ∘ₗ φ := LinearMap.ext fun _ => rfl
  have hdiag : LinearMap.toMatrix block_extract_lower_right bool_flag_fin4 ι = Matrix.diagonal fun i => Ideal.smithCoeffs b I hI i := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change bool_flag_fin4.repr (block_extract_lower_right j : S) i = _
    rw [Ideal.selfBasis_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  have hunit := LinearEquiv.isUnit_det ψ bool_flag_fin4 block_extract_lower_right
  refine ⟨hunit.unit, ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix bool_flag_fin4, h_lmul_eq_comp, LinearMap.toMatrix_comp bool_flag_fin4 block_extract_lower_right bool_flag_fin4, Matrix.det_mul,
    hdiag, Matrix.det_diagonal, IsUnit.unit_spec]
  rfl

lemma charpoly_associated_to_norm_KX {S : Type*} [CommRing S] [IsDomain S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ} (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (multiplication_by_X_endomorphism K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set d := Ideal.smithCoeffs b (Ideal.span {x}) hI
  have hd : ∀ i, d i ≠ 0 := Ideal.smithCoeffs_ne_zero b _ hI
  have : ∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i}) := fun i => (AdjoinRoot.powerBasis (hd i)).finite
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have hfin : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨hfin, ?_⟩
  rw [← charpoly_invariant_under_KX_iso e, charpoly_eq_product_of_principal_ideals n d hd]
  refine Associated.trans ?_ (smith_coeffs_associated_to_norm b hx hI)
  refine Associated.prod _ _ _ fun i _ => associated_mul_unit_left (d i) _ ?_
  exact isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hd i))).isUnit

lemma charpoly_divisibility_ideal_inclusion [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S] [Algebra K S]
    [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J) [Module.Finite K (S ⧸ I)]
    [Module.Finite K (S ⧸ J)] : (multiplication_by_X_endomorphism K (S ⧸ J)).charpoly ∣ (multiplication_by_X_endomorphism K (S ⧸ I)).charpoly := by
  refine charpoly_divides_under_surjection_root_height_bounds_3 _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K) ?_ ?_
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk I s, rfl⟩
  · exact LinearMap.ext fun v => map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v

lemma finite_quotient_of_ideal_inclusion {S : Type*} [CommRing S] [Algebra K S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] : Module.Finite K (S ⧸ J) := by
  refine Module.Finite.of_surjective (Ideal.Quotient.factorₐ K hIJ).toLinearMap fun z => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk I s, rfl⟩

end Charpoly

theorem transcendence_degree_inequality_proved : matrix_column_space := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.divisor_x_is_variable
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let A_j_is_valid_bound := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis A_j_is_valid_bound
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis A_j_is_valid_bound
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with h_x_def
  set y : AdjoinRoot G := AdjoinRoot.mk G (dot_product_eval G ^ p) with h_y_def_2
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * dot_product_eval G) ^ p) with h_w_def_2
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * dot_product_eval G)) with mobius_periodicity_diff
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [h_w_def_2, h_x_def, h_y_def_2, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos hA.a1 (by have := hA.N2; omega)) (by have := hA.N2; omega)
  have h_ne_zero_right : Δ ≠ 0 := by
    intro h
    have := hA.nat_degree_eq
    rw [h, natDegree_zero] at this
    omega
  have phi_zero : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    rw [hA.nat_degree_eq] at this
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [h_x_def, map_pow, map_pow, ← hA.norm]
  have norm_sq_bound_5 : Algebra.norm K[X] w = Φ ^ p := by rw [h_w_def_2, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ h_ne_zero_right hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at norm_sq_bound_5
    exact pow_ne_zero _ phi_zero norm_sq_bound_5.symm
  obtain ⟨hfx, h_witness_102⟩ := charpoly_associated_to_norm_KX (K := K) A_j_is_valid_bound hx0
  obtain ⟨hfw, h_charpoly_result⟩ := charpoly_associated_to_norm_KX (K := K) A_j_is_valid_bound hw0
  set J := Ideal.span {x, w} with def_j_eq
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_pos_weight : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := finite_quotient_of_ideal_inclusion hxJ
  have charpoly_dvd_delta_pow : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (charpoly_divisibility_ideal_inclusion hxJ).trans (hnx ▸ h_witness_102.dvd)
  have h_charpoly_dvd : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (charpoly_divisibility_ideal_inclusion h_pos_weight).trans (norm_sq_bound_5 ▸ h_charpoly_result.dvd)
  set γ := gcd Δ Φ with h_gcd_def
  have h_diag_bound_2 : γ ≠ 0 := fun h => h_ne_zero_right ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd phi_zero
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have h_delta_bound : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' h_diag_bound_2 (gcd_dvd_left Δ Φ)).symm
  have h_phi_prop : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' h_diag_bound_2 (gcd_dvd_right Δ Φ)).symm
  have v_le_bound_expr : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [h_delta_bound, h_phi_prop]
    linear_combination (-(γ ^ p)) * hαβ
  have h_charpoly_divides : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    v_le_bound_expr ▸ dvd_add (dvd_mul_of_dvd_right charpoly_dvd_delta_pow α) (dvd_mul_of_dvd_right h_charpoly_dvd β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (multiplication_by_X_endomorphism K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_charpoly_divides (pow_ne_zero _ h_diag_bound_2)
  have h_degree_bound_29 : γ.natDegree + 2 * N < Δ.natDegree := by
    rw [hA.nat_degree_eq]
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (multiplication_by_X_endomorphism K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h_witness_102)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with hessian_def
  let phi_is_nonzero : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have existence_of_differentiable_determinant_function : J.restrictScalars K ≤ LinearMap.ker phi_is_nonzero := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ phi_is_nonzero existence_of_differentiable_determinant_function ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have h_finrank_le := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end bounded_height_framework.D
