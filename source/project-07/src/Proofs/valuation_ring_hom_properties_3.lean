module
public import Proofs.dual_basis_filtration_transfer

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem val_agrees_with_phi_valuation_filtration_derivatives {z : valuation_data_diophantine_approximation_framework_2 L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem val_coe_eq_phi (z : valuation_data_diophantine_approximation_framework_2 L F) (y : z.A) : z.val (y : L) = z.φ y := val_agrees_with_phi_valuation_filtration_derivatives y.2

private theorem add_preserves_val {z : valuation_data_diophantine_approximation_framework_2 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives (z.A.add_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives ha, val_agrees_with_phi_valuation_filtration_derivatives hb, ← map_add]; rfl

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {z : valuation_data_diophantine_approximation_framework_2 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives (z.A.mul_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives ha, val_agrees_with_phi_valuation_filtration_derivatives hb, ← map_mul]; rfl

private theorem val_neg_on_sub {z : valuation_data_diophantine_approximation_framework_2 L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives (z.A.neg_mem ha), val_agrees_with_phi_valuation_filtration_derivatives ha, ← map_neg]; rfl

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z.A.one_mem, ← map_one z.φ]; rfl

private theorem rel_inv_eq_inv_val {z : valuation_data_diophantine_approximation_framework_2 L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have kernel_nonzero : a ≠ 0 := by rintro rfl; exact h0 (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations ha ha'
  rw [mul_inv_cancel₀ kernel_nonzero, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem val_map_det {ι : Type} [Fintype ι] [DecidableEq ι] (z : valuation_data_diophantine_approximation_framework_2 L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have boolean_component_weight : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact val_agrees_with_phi_valuation_filtration_derivatives (h i j)
  rw [boolean_component_weight, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact val_coe_eq_phi z _

private theorem val_finprod {ι : Type} [Fintype ι] (z : valuation_data_diophantine_approximation_framework_2 L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (val_coe_eq_phi z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_agrees_with_phi_valuation_filtration_derivatives (h i)).symm

private def compatible_subring (z : valuation_data_diophantine_approximation_framework_2 L F) (z' : valuation_data_diophantine_approximation_framework_2 L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, valuation_preserves_multiplication_valuation_ring_hom_and_derivations ha.2.1 hb.2.1, valuation_preserves_multiplication_valuation_ring_hom_and_derivations ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, add_preserves_val ha.2.1 hb.2.1, add_preserves_val ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, val_neg_on_sub ha.2.1, val_neg_on_sub ha.1, ha.2.2]⟩

private theorem mem_compatible_subring_iff {z : valuation_data_diophantine_approximation_framework_2 L F} {z' : valuation_data_diophantine_approximation_framework_2 L' F} {ψ : L →+* L'} {a : L} :
    a ∈ compatible_subring z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem compatible_subring_inv {z : valuation_data_diophantine_approximation_framework_2 L F} {z' : valuation_data_diophantine_approximation_framework_2 L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ compatible_subring z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ compatible_subring z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := mem_compatible_subring_iff.1 ha
  have k_nonneg : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have choice_I2_lower_bound := hz a h1 h0
  have choice_alpha_exponential_bound := hz' _ h2 k_nonneg
  refine mem_compatible_subring_iff.2 ⟨choice_I2_lower_bound, by rw [map_inv₀]; exact choice_alpha_exponential_bound, ?_⟩
  rw [map_inv₀, rel_inv_eq_inv_val h2 choice_alpha_exponential_bound k_nonneg, rel_inv_eq_inv_val h1 choice_I2_lower_bound h0, h3]

end Values

section Algebra

private theorem det_mem_subring_heights_valuations_kahler {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem inv_matrix_mem_subring {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem ring_hom_map_matrix_inv {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem sum_derivations_eval {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem derivation_preserves_subring_closure_heights_valuations_kahler_3 {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem coeff_range_iff_subring {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem eval2_commutes_with_ring_hom_map {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    edge_point (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [edge_point]
  | add p r hp hr =>
    simp only [edge_point] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [edge_point] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem teichmuller_coeff_map {L F A : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (one_point_to_dual z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [one_point_to_dual, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {P' : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem jacobian_matrix_commutes_with_psi (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => one_point_coords P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => one_point_coords P (.inl j) b) := by
  ext j b
  simp [one_point_coords, hx]

private theorem pd_operator_commutes_with_psi (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.witt_polynomial_data_index_type) (g : P.L) :
    derived_automorphism P' a (ψ g) = ψ (derived_automorphism P a g) := by
  rw [derived_automorphism, derived_automorphism, sum_derivations_eval, sum_derivations_eval, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, jacobian_matrix_commutes_with_psi ψ hx, ring_hom_map_matrix_inv]

private theorem iterated_derivative_map_commutes_with_psi (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) :
    MvPolynomial.map ψ (mv_polynomial_derivation_lift P p) = mv_polynomial_derivation_lift P' (MvPolynomial.map ψ p) := by
  simp only [mv_polynomial_derivation_lift, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, pd_operator_commutes_with_psi ψ hx hpd]

private theorem iterated_operator_map_commutes_with_psi (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) :
    MvPolynomial.map ψ ((mv_polynomial_derivation_lift P)^[m] p) = (mv_polynomial_derivation_lift P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, iterated_derivative_map_commutes_with_psi ψ hx hpd]

private theorem commutes_with_psi_heights_valuations_kahler_2 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (partial_derivative_coeff_test_matrix_bilinear_expansion P f m) = partial_derivative_coeff_test_matrix_bilinear_expansion P' (ψ f) m := by
  rw [partial_derivative_coeff_test_matrix_bilinear_expansion, partial_derivative_coeff_test_matrix_bilinear_expansion, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, iterated_operator_map_commutes_with_psi ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem commutes_with_psi_heights_valuations_kahler_3 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (characteristic_polynomial_value P e) = characteristic_polynomial_value P' e := by
  simp [characteristic_polynomial_value, map_prod, hx]

private theorem equals_map_psi (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    normalized_derivation_polynomial P' e D = MvPolynomial.map ψ (normalized_derivation_polynomial P e D) := by
  rw [normalized_derivation_polynomial, normalized_derivation_polynomial, hankel_determinant, hankel_determinant, RingHom.map_det, ← commutes_with_psi_heights_valuations_kahler_3 ψ hx, ← commutes_with_psi_heights_valuations_kahler_3 ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [commutes_with_psi_heights_valuations_kahler_2 ψ hx hpd]

end Transport

section indexing_map_density_and_fiber_bounds
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {ι : Type}
  [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K)

private theorem nonzero_valuation_implies_in_ring {O : upper_range_set F K} {f : K} (h : valuation_apply_x O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [valuation_apply_x, hf])

private def generating_set_P : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def subring_closure_of_generators : Subring P.L := Subring.closure (generating_set_P P q)

private def extended_subring_with_inverses : Subring P.L :=
  Subring.closure (generating_set_P P q ∪ {((Matrix.of fun j b => one_point_coords P (.inl j) b).det)⁻¹, (characteristic_polynomial_value P 0)⁻¹})

variable {P q}

private theorem left_variable_in_prime_filter {j : 𝓑.witt_polynomial_data_index_type} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ subring_closure_of_generators P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem algebra_map_in_prime_filter (c : F) : algebraMap F P.L c ∈ subring_closure_of_generators P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem g_upper_bound : subring_closure_of_generators P q ≤ extended_subring_with_inverses P q :=
  Subring.closure_mono Set.subset_union_left

private theorem matrix_det_in_prime_filter (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => one_point_coords P (.inl j) b).det ∈ subring_closure_of_generators P q :=
  det_mem_subring_heights_valuations_kahler _ _ fun j b => left_variable_in_prime_filter (hs j b)

private theorem power_in_prime_filter (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : characteristic_polynomial_value P e ∈ subring_closure_of_generators P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (left_variable_in_prime_filter (ht j))

private theorem pd_closed_on_prime_filter (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.witt_polynomial_data_index_type) :
    ∀ g ∈ subring_closure_of_generators P q, P.pd (.inl j) g ∈ subring_closure_of_generators P q := by
  refine derivation_preserves_subring_closure_heights_valuations_kahler_3 _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.pd_diagonal]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact left_variable_in_prime_filter (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem pd_preserves_subalgebra (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.witt_polynomial_data_index_type) :
    ∀ g ∈ extended_subring_with_inverses P q, P.pd (.inl j) g ∈ extended_subring_with_inverses P q := by
  have key : ∀ u ∈ subring_closure_of_generators P q, u⁻¹ ∈ extended_subring_with_inverses P q → P.pd (.inl j) u⁻¹ ∈ extended_subring_with_inverses P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (g_upper_bound (pd_closed_on_prime_filter hD j u hu))
  refine derivation_preserves_subring_closure_heights_valuations_kahler_3 _ _ ?_
  rintro g (hg | hg)
  · exact g_upper_bound (pd_closed_on_prime_filter hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (matrix_det_in_prime_filter hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (power_in_prime_filter ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem inverse_matrix_entry_in_prime_cone (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.witt_polynomial_data_index_type) :
    (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j ∈ extended_subring_with_inverses P q :=
  inv_matrix_mem_subring _ _ (fun j b => g_upper_bound (left_variable_in_prime_filter (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem stays_in_A (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.witt_polynomial_data_index_type) {g : P.L} (hg : g ∈ extended_subring_with_inverses P q) :
    derived_automorphism P a g ∈ extended_subring_with_inverses P q := by
  rw [derived_automorphism, sum_derivations_eval]
  exact sum_mem fun j _ => mul_mem (inverse_matrix_entry_in_prime_cone hs a j) (pd_preserves_subalgebra hs ht hD j g hg)

private theorem preserves_mv_poly_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L}
    (hp : p ∈ (MvPolynomial.map (extended_subring_with_inverses P q).subtype).range) :
    mv_polynomial_derivation_lift P p ∈ (MvPolynomial.map (extended_subring_with_inverses P q).subtype).range := by
  have hc := (coeff_range_iff_subring _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, stays_in_A hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem coeff_poly_in_set (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ extended_subring_with_inverses P q) (m : ℕ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion P g m ∈ (MvPolynomial.map (extended_subring_with_inverses P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ extended_subring_with_inverses P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) (extended_subring_with_inverses P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ extended_subring_with_inverses P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact g_upper_bound (algebra_map_in_prime_filter _)
  rw [partial_derivative_coeff_test_matrix_bilinear_expansion, MvPolynomial.smul_eq_C_mul]
  have is_match_at : ∀ n, (mv_polynomial_derivation_lift P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (extended_subring_with_inverses P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact preserves_mv_poly_range hs ht hD ih
  exact mul_mem (hC _ hfac) (is_match_at m)

private theorem in_mv_poly_range_heights_valuations_kahler_3 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    normalized_derivation_polynomial P e D ∈ (MvPolynomial.map (extended_subring_with_inverses P q).subtype).range := by
  have hg : characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ extended_subring_with_inverses P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (g_upper_bound (power_in_prime_filter ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact det_mem_subring_heights_valuations_kahler _ _ fun i j => coeff_poly_in_set hs ht hD hg _

end indexing_map_density_and_fiber_bounds

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {P' : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι')}
  {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {r : ι → upper_range_set F K} {r' : ι' → upper_range_set F K}
  {z : valuation_data_diophantine_approximation_framework_2 P.L F} {z' : valuation_data_diophantine_approximation_framework_2 P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem prime_filter_le_under_ring_hom (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : derivation_valuation_ring P z (Sum.elim q r)) (hz' : derivation_valuation_ring P' z' (Sum.elim q r')) :
    subring_closure_of_generators P q ≤ compatible_subring z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine mem_compatible_subring_iff.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine mem_compatible_subring_iff.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem prime_cone_le_under_ring_hom (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : derivation_valuation_ring P z (Sum.elim q r)) (hz' : derivation_valuation_ring P' z' (Sum.elim q r')) (hN : separating_valuations_heights_valuations_kahler 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    extended_subring_with_inverses P q ≤ compatible_subring z z' ψ.toRingHom := by
  have hb := prime_filter_le_under_ring_hom ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine compatible_subring_inv hz.inv hz'.inv (hb (matrix_det_in_prime_filter hs)) ?_
      rw [val_map_det z (Matrix.of fun j b => one_point_coords P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => one_point_coords P (.inl j) b) j b)) =
          Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine compatible_subring_inv hz.inv hz'.inv (hb (power_in_prime_filter ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [characteristic_polynomial_value, val_finprod z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, val_neg_on_sub (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def sum_empty_embedding (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem coefficient_matching_under_extension_conclusion : coefficient_matching_under_extension := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' h_coeff hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, psi_eq_aeval, pderiv_comm, -⟩ := h_coeff F K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty) (𝓑.witt_polynomial_data_index_type ⊕ M) P P'
    (sum_empty_embedding 𝓑.witt_polynomial_data_index_type M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => psi_eq_aeval (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => pderiv_comm (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    nonzero_valuation_implies_in_ring (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := prime_cone_le_under_ring_hom ψ hx hz hz' hN hs ht
  obtain ⟨H₀, h_mem_ideal⟩ := in_mv_poly_range_heights_valuations_kahler_3 hs ht hD e D (P := P)
  let h_iso_2 : extended_subring_with_inverses P q →+* z'.A :=
    (ψ.toRingHom.comp (extended_subring_with_inverses P q).subtype).codRestrict z'.A
      fun g => (mem_compatible_subring_iff.1 (hle g.2)).2.1
  let w : M → 𝓑.witt_polynomial_data_index_type → z'.A := fun i a => ⟨one_point_coords P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : normalized_derivation_polynomial P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map h_iso_2 H₀) := by
    rw [equals_map_psi ψ.toRingHom hx hpd, ← h_mem_ideal, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : edge_point (fun i => one_point_coords P' (.inr i)) (normalized_derivation_polynomial P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_iso_2 H₀)) := by
    rw [hP']
    exact eval2_commutes_with_ring_hom_map z'.A.subtype w _
  have hR : edge_point (fun i a => valuation_apply_x (x i) (𝓑.s a)) (one_point_to_dual z (normalized_derivation_polynomial P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_iso_2 H₀)) := by
    rw [← eval2_commutes_with_ring_hom_map z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← val_coe_eq_phi]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [teichmuller_coeff_map, ← h_mem_ideal, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← val_coe_eq_phi]
      exact ((mem_compatible_subring_iff.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), val_coe_eq_phi _ _⟩

end valuation_height_bounds_4.heights_valuations_kahler
