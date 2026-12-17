import Proofs.valuation_derivative_bounds
import Proofs.charpoly_degree_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

private lemma max_gen_eigenspace_as_ker {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) {k : ℕ}
    (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  refine le_antisymm ?_ fun v boolean_component_weight ↦ (f.mem_maxGenEigenspace μ v).2 ⟨k, boolean_component_weight⟩
  rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
  exact fun v boolean_component_weight ↦ Module.End.pow_map_zero_of_le hk boolean_component_weight

private lemma finrank_ker_eq_finrank_coker {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

private lemma charpoly_divides_under_surjection_root_height_bound_homogenization [IsAlgClosed K] {V W : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : g ∘ₗ π = π ∘ₗ f) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [max_gen_eigenspace_as_ker f μ (k := k) (Nat.le_add_right _ _),
    max_gen_eigenspace_as_ker g μ (k := k) (Nat.le_add_left _ _),
    finrank_ker_eq_finrank_coker, finrank_ker_eq_finrank_coker]
  have hc := Module.End.commute_pow_left_of_commute
    (f := π) (g := f - μ • 1) (g₂ := g - μ • 1)
    (by ext v; simpa using LinearMap.congr_fun h v) k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ π ?_) fun w ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨π v, LinearMap.congr_fun hc v⟩
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

private def x_action_endomorphism (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] : Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

private lemma x_action_charpoly_invariant {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W]
    [Module K W] [IsScalarTower K K[X] W] [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) :
    (x_action_endomorphism K W).charpoly = (x_action_endomorphism K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (x_action_endomorphism K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, x_action_endomorphism]

private lemma x_action_charpoly_quotient {d : K[X]} (hd : d ≠ 0)
    [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (x_action_endomorphism K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : x_action_endomorphism K (K[X] ⧸ Ideal.span {d}) =
      Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk _ (X * q) = Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ q
    rw [map_mul]
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

private lemma x_action_charpoly_product_quotients {n : ℕ} (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (x_action_endomorphism K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly =
      ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [x_action_charpoly_invariant (Fin.consLinearEquiv K[X] fun i ↦ K[X] ⧸ Ideal.span {d i}),
      show x_action_endomorphism K ((K[X] ⧸ Ideal.span {d 0}) ×
          ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (x_action_endomorphism K _).prodMap (x_action_endomorphism K _) from rfl, LinearMap.charpoly_prodMap,
      x_action_charpoly_quotient (hd 0), ih _ fun i ↦ hd i.succ, Fin.prod_univ_succ]

private lemma charpoly_associated_to_norm {S : Type*} [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ}
    (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (x_action_endomorphism K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hd := Ideal.smithCoeffs_ne_zero b _ hI
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨this, ?_⟩
  rw [← x_action_charpoly_invariant e, x_action_charpoly_product_quotients _ hd]
  refine .trans (.prod _ _ _ fun i _ ↦ associated_mul_unit_left _ _ ?_)
    (associated_norm_prod_smith b hx).symm
  exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hd i))).isUnit

private lemma charpoly_divides_ideal_containment [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] [Module.Finite K (S ⧸ J)] :
    (x_action_endomorphism K (S ⧸ J)).charpoly ∣ (x_action_endomorphism K (S ⧸ I)).charpoly :=
  charpoly_divides_under_surjection_root_height_bound_homogenization _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K)
    (Ideal.Quotient.factor_surjective hIJ)
    (LinearMap.ext fun v ↦ (map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v).symm)

end Charpoly

theorem main_finrank_bound_trivial : main_finrank_bound := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, h_j_bound_2⟩ := hA.factorization_bound
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  let A_j_is_valid_bound := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := .of_basis A_j_is_valid_bound
  have : Module.Finite K[X] (AdjoinRoot G) := .of_basis A_j_is_valid_bound
  set x := AdjoinRoot.mk G (derivative G ^ p) with hx
  set y := AdjoinRoot.mk G (formal_derivative_x G ^ p) with hy
  set w := AdjoinRoot.mk G ((u * derivative G + v * formal_derivative_x G) ^ p) with hw
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * formal_derivative_x G))
  have h_w_decomposition : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hw, hx, hy, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hΔ : Δ.natDegree = a * N * (N - 1) := hA.h_nat_degree_eq
  have h_ne_zero_right : Δ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) <| by
    have := h_j_bound_2 1 (one_dvd _) (one_dvd _)
    omega
  have phi_zero : Φ ≠ 0 := fun h ↦ by
    have := h_j_bound_2 Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hx, map_pow, map_pow, ← hA.discriminant_formula_via_norm_derivative]
  have norm_sq_bound : Algebra.norm K[X] w = Φ ^ p := by rw [hw, map_pow, map_pow]
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero p h_ne_zero_right (by rw [← hnx, h, Algebra.norm_zero])
  have hw0 : w ≠ 0 := fun h ↦ pow_ne_zero p phi_zero (by rw [← norm_sq_bound, h, Algebra.norm_zero])
  obtain ⟨_, h_witness_38⟩ := charpoly_associated_to_norm (K := K) A_j_is_valid_bound hx0
  obtain ⟨_, h_charpoly_result⟩ := charpoly_associated_to_norm (K := K) A_j_is_valid_bound hw0
  set J := Ideal.span {x, w}
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_pos_weight : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) :=
    Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hxJ).toLinearMap)
      (Ideal.Quotient.factor_surjective hxJ)
  have charpoly_dvd_delta_pow := (charpoly_divides_ideal_containment (K := K) hxJ).trans (hnx ▸ h_witness_38.dvd)
  have h_charpoly_dvd := (charpoly_divides_ideal_containment (K := K) h_pos_weight).trans (norm_sq_bound ▸ h_charpoly_result.dvd)
  set γ := gcd Δ Φ
  have h_diag_bound : γ ≠ 0 := fun h ↦ h_ne_zero_right ((gcd_eq_zero_iff Δ Φ).mp h).1
  obtain ⟨α, β, hαβ⟩ := (isCoprime_div_gcd_div_gcd phi_zero).pow (m := p) (n := p)
  have delta_eq := EuclideanDomain.mul_div_cancel' h_diag_bound (gcd_dvd_left Δ Φ)
  have h_mul_div_cancel := EuclideanDomain.mul_div_cancel' h_diag_bound (gcd_dvd_right Δ Φ)
  have h_gamma_one_zero : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    rw [← delta_eq, ← h_mul_div_cancel]
    linear_combination (-(γ ^ p)) * hαβ
  have h_charpoly_divides : (x_action_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    h_gamma_one_zero ▸ dvd_add (dvd_mul_of_dvd_right charpoly_dvd_delta_pow α) (dvd_mul_of_dvd_right h_charpoly_dvd β)
  have left_kernel_of_one_minus_eps : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (x_action_endomorphism K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_charpoly_divides (pow_ne_zero _ h_diag_bound)
  have hγ : γ.natDegree + 2 * N < Δ.natDegree :=
    hΔ ▸ h_j_bound_2 γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [finrank_quotient_span_eq_natDegree_norm A_j_is_valid_bound hx0, hnx, natDegree_pow]
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y)
  let φ : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have existence_of_differentiable_determinant_function : J.restrictScalars K ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hz
    have main_conjunction_third_group_holds : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨Ideal.Quotient.mk _ (s * AdjoinRoot.mk G (v ^ p)), ?_⟩
    simp only [L, LinearMap.mulLeft_apply, h_w_decomposition, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, map_add, map_mul, main_conjunction_third_group_holds]
    ring
  have h_finrank_le := LinearMap.finrank_le_finrank_of_surjective
    (f := (J.restrictScalars K).liftQ φ existence_of_differentiable_determinant_function ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap) fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  have hmul : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree :=
    Nat.mul_le_mul_left p (by omega)
  rw [hQ] at hsum
  rw [mul_add] at hmul
  change p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end multivariate_polynomial_homogeneous.heights_valuations_kahler
