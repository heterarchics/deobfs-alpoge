import Proofs.integer_lattice_symplectic
import Proofs.schmidt_evertse_height_bound

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def block_diagonal_submatrix_matrix_quadratic_forms_3 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def slice_pair {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem dot_product_decomposition_matrix_quadratic_forms_3 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem block_diagonal_matvec_component_matrix_quadratic_forms {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem exists_surjective_pairing {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, slice_pair ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [slice_pair]⟩

omit [Fintype I] [DecidableEq I] in
private theorem membership_iff_componentwise_matrix_quadratic_forms (a : rational_pair_type (Fin h)) :
    a ∈ integer_lattice_subgroup (Fin h) ↔ ∀ i, slice_pair ε i a ∈ integer_lattice_subgroup (Fin g) := by
  simp only [integer_lattice_subgroup, slice_pair, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem block_diag_preserves_property_matrix_quadratic_forms_3 (sym_implies : ∀ i, valid_kahler_potential (Ω i)) :
    valid_kahler_potential (block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω) := by
  have hs : (block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (sym_implies i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [block_diagonal_submatrix_matrix_quadratic_forms_3, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dot_product_decomposition_matrix_quadratic_forms_3 ε]
  simp only [block_diagonal_matvec_component_matrix_quadratic_forms]
  refine Finset.sum_pos' (fun i _ => (sym_implies i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (sym_implies _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem bilinear_form_decomposition_matrix_quadratic_forms_3 (a b : rational_pair_type (Fin h)) :
    rational_symplectic_form a b = ∑ i, rational_symplectic_form (slice_pair ε i a) (slice_pair ε i b) := by
  simp only [rational_symplectic_form, dot_product_decomposition_matrix_quadratic_forms_3 ε a.1, dot_product_decomposition_matrix_quadratic_forms_3 ε a.2,
    Finset.sum_sub_distrib, slice_pair]

omit [DecidableEq I] in
private theorem pairing_decomposition_matrix_quadratic_forms (a b : phase_space_pair (Fin h)) :
    symplectic_form_gaussian_sum_identities a b = ∑ i, symplectic_form_gaussian_sum_identities (slice_pair ε i a) (slice_pair ε i b) := by
  simp only [symplectic_form_gaussian_sum_identities, dot_product_decomposition_matrix_quadratic_forms_3 ε a.1, dot_product_decomposition_matrix_quadratic_forms_3 ε a.2,
    Finset.sum_sub_distrib, slice_pair]

omit [DecidableEq I] in
private theorem additive_to_multiplicative_matrix_quadratic_forms (t : I → ℂ) : complex_exponential_factor (∑ i, t i) = ∏ i, complex_exponential_factor (t i) := by
  simp only [complex_exponential_factor, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem quotient_ring_equiv_pi :
    ∃ Q : rational_pair_type (Fin h) ⧸ integer_lattice_subgroup (Fin h) ≃+ (I →
    rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)),
    ∀ (a : rational_pair_type (Fin h)) i, Q a i = (slice_pair ε i a : rational_pair_type (Fin g)) := by
  let φ : rational_pair_type (Fin h) →+ (I → rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (slice_pair ε i a : rational_pair_type (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := exists_surjective_pairing ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : integer_lattice_subgroup (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [membership_iff_componentwise_matrix_quadratic_forms ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem product_function_bound {F : I → phase_space_pair (Fin g) → ℂ} (hF : ∀ i,
    is_modular_form_condition (Ω i) (integer_lattice_subgroup _) q (F i)) :
    is_modular_form_condition (block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω) (integer_lattice_subgroup _) q fun x => ∏ i, F i (slice_pair ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : phase_space_pair (Fin h)) (i : I) :
      (fun k => shifted_momentum (block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω) a (ε.symm (k, i))) = shifted_momentum (Ω i)
        (slice_pair ε i a) :=
    congrArg (· + embed_real_to_complex_gaussian_sum_identities (slice_pair ε i a).2) (block_diagonal_matvec_component_matrix_quadratic_forms ε Ω
      (embed_real_to_complex_gaussian_sum_identities a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dot_product_decomposition_matrix_quadratic_forms_3 ε (embed_real_to_complex_gaussian_sum_identities a.1), Finset.mul_sum, additive_to_multiplicative_matrix_quadratic_forms,
      Finset.prod_mul_distrib]
    rfl
  · simp only [gauss_kernel_twist, pairing_decomposition_matrix_quadratic_forms ε, Complex.ofReal_sum, Finset.mul_sum,
      additive_to_multiplicative_matrix_quadratic_forms, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((membership_iff_componentwise_matrix_quadratic_forms ε l).1 hl i))
      (slice_pair ε i a)

omit [DecidableEq I] in
theorem product_nonzero_matrix_quadratic_forms {F : I → phase_space_pair (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : phase_space_pair (Fin h) => ∏ i, F i (slice_pair ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := exists_surjective_pairing ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

def bounded_torsion_points_matrix_quadratic_forms_3 (g d t : ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K), Module.finrank ℚ K ≤ d →
  topological_krull_dim A ≤ g → {P : points_over_algebra A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : admissible_prime_spectrum A | IsOfFinAddOrder P ∧ ∀ s : intermediate_field_degree_as_set_function K, s • P = P}.encard ≤ t

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem scaled_set_encard_bound_matrix_quadratic_forms_3 (X : abelian_scheme_data g k Γ) (c₀ : c ≠ 0)
    {S T : Set (rational_pair_type (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have sandwich_submodule : ∀ y : rational_pair_type (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : pair_of_fin_functions (Fin g) (c * k),
    y = (k • scale_lattice_point_rat b : rational_pair_type (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      lattice_membership_integer_components.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (lattice_membership_integer_components.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (rational_pair_type (Fin g) ⧸ X.lattice) × pair_of_fin_functions (Fin g) (c * k)) :
    rational_pair_type (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • scale_lattice_point_rat x.2 : rational_pair_type (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := sandwich_submodule (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def pair_growth_function (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem iterate_second_component_monotone (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((pair_growth_function c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (pair_growth_function c B G x))

private theorem computable_iterate_second_component {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((pair_growth_function c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := computable_function_closure_alt.computable_fst_computable_function_closure_alt .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt a k) .fst
  computable_function_closure_alt.computable_snd_computable_function_closure_alt (computable_function_closure_alt.computable_iterate_computable_function_closure_alt (h := pair_growth_function c B)
    ((computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt k k) a).pair
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_snd_computable_function_closure_alt .snd)
      (computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt b
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt p p)) (.const 1)))) .succ (.const _))

theorem iterate_lower_bound_matrix_quadratic_forms (restrict : dimension_reduction_property) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : abelian_scheme_data g k ⊤), g + k ≤ t → X.greedy_fix.encard ≤ B t ∨
      ∃ p, X.special_projection_data p (c t) ∧ ∀ y ∈ X.greedy_fix, ∃ a, c t • y = (p a : rational_pair_type (Fin g)))
    (G j a : ℕ) (X : abelian_scheme_data g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.greedy_fix.encard ≤ ((pair_growth_function c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (iterate_second_component_monotone c B G j
        (pair_growth_function c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (pair_growth_function c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((scaled_set_encard_bound_matrix_quadratic_forms_3 X (c₀ (G + k)) (T := {y ∈ X.greedy_fix | ∃ a,
      y = (p a : rational_pair_type (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.greedy_fix.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem fin_add_order_encard_inequality {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) :
    {P : points_over_algebra A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : admissible_prime_spectrum A | IsOfFinAddOrder P ∧ ∀ s : intermediate_field_degree_as_set_function K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := points_over_algebra.points_map_galois_scheme_definitions A (algebraMap K algebraic_closure_Q_galois_scheme_definitions) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      points_over_algebra.ext ?_⟩) fun P _ Q _ e => points_over_algebra.ext ?_
  · change spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component =
      spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component
    rw [← Category.assoc, spec_map_of_ring_hom_galois_scheme_definitions, spec_map_of_ring_hom_galois_scheme_definitions, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      galois_ringhom_compat_algebra_map]
  · have : Flat (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
    exact (cancel_epi (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap K algebraic_closure_Q_galois_scheme_definitions))).1 (congrArg points_over_algebra.to_left_component e)

theorem existence_of_computable_pair_function (start : bounded_torsion_existence_matrix_quadratic_forms_2) (induced : fixed_points_monotone_in_index_matrix_quadratic_forms_3) (zero : computable_special_projection_existence)
    (restrict : dimension_reduction_property) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : abelian_scheme_data g k ⊤), g + k ≤ t → X.nondegeneracy_condition_theta_series_lattice_action (r t) → X.greedy_fix.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      bounded_torsion_points_matrix_quadratic_forms_3 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : abelian_scheme_data g 1 ⊤), g ≤ G → X.greedy_fix.encard ≤ T G := by
    refine ⟨_, fun hc => computable_iterate_second_component (c := fun t => (H (t + r t)).factorial)
      (computable_function_closure_alt.computable_factorial_computable_function_closure_alt (hH.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (iterate_lower_bound_matrix_quadratic_forms restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 8) .fst)
      (hD.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(fin_add_order_encard_inequality A).trans k, k⟩

end matrix_quadratic_forms

end
