import Proofs.abelian_variety_polarization
import Proofs.abelian_variety_period_torsor
import Proofs.gauss_sum_theta_transfer
import Proofs.nsmul_subgroup_lattice_extremum

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

structure abelian_lift_structure (X : shimura_data_gaussian_sum_identities M e ε (Fin g))
    (π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A) (W : Matrix n n ℂ)
    (φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)) (l : ℕ) : Prop where
  sc_iterate_predicate : is_good_period_map A X π
  sg : valid_kahler_potential W
  iso : is_compatible_lattice_family W X.Ω φ l
  surjective_cover : ∀ x : ι → rational_pair_type (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ integer_lattice_subgroup n
  up : ∀ a ∈ integer_lattice_subgroup n, ∀ i, π (l • φ i a) = 0

def galois_compatibility_condition_abelian_variety_period_torsor (ε : ℚ → alg_closure_Q) (π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A) (φ : ι →
    rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)) (γ : field_fixing_subgroup K) :
    Prop :=
  gamma_torsion_and_fixed_point A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (rational_symplectic_form a b)) = ε (rational_symplectic_form (U a) (U b))) →
    ∃ U' : rational_pair_type n →ₗ[ℚ] rational_pair_type n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ integer_lattice_subgroup n → U' a - a ∈ integer_lattice_subgroup n

def fixed_by_ring_autos_mod_p {C : Type} [AddCommGroup C] (w : field_fixing_subgroup K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : alg_closure_Q →+* PadicAlgCl p) (γ : field_fixing_subgroup K), m < p →
    near_identity_mod_p i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
variable {l : ℕ}

theorem period_matrix_isomorphism_product {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type n'} {N : ℕ}
      (h : is_compatible_lattice_family Ω Ω' φ N)
    (sym_implies : valid_kahler_potential Ω) (h_is_symm : valid_kahler_potential Ω') :
      ∃ T : ι → phase_space_pair n → phase_space_pair n', (∀ i a, T i (cast_rat_to_real_pair a) = cast_rat_to_real_pair (φ i a)) ∧
      ∀ F, oscillatory_integrand_class Ω' 1 F → oscillatory_integrand_class Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, gauss_kernel_twist 1 (cast_rat_to_real_pair (φ i w)) F = F) →
        gauss_kernel_twist 1 (cast_rat_to_real_pair w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => linear_map_extends_to_continuous (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, symplectic_form_gaussian_sum_identities (T i x) (T i y) = symplectic_form_gaussian_sum_identities x y :=
    fun x y => embedding_dense_range_gaussian_sum_identities.induction_on₂
    (p := fun x y => ∑ i, symplectic_form_gaussian_sum_identities (T i x) (T i y) = symplectic_form_gaussian_sum_identities x y)
    (isClosed_eq (by unfold symplectic_form_gaussian_sum_identities; fun_prop) (by
      unfold symplectic_form_gaussian_sum_identities; fun_prop)) (fun a b => by
      simp only [hT, embedding_preserves_pairing]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨oscillatory_integrand_class.finprod_2 sym_implies (l := fun _ => 1) (fun _ =>
    h_is_symm)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => embedding_dense_range_gaussian_sum_identities.induction_on
      (p := fun x => shifted_momentum Ω' (T i x) = A i *ᵥ shifted_momentum Ω x) x
      (isClosed_eq (by unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop) (by
        unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [gauss_kernel_twist, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, complex_exponential_factor (∑ i, f i) = ∏ i, complex_exponential_factor (f i) from fun f => by
      rw [complex_exponential_factor, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

theorem abelian_lift_structure.abelian_lift_galois_action (z : abelian_lift_structure X π W φ l) :
    ∃ c θ, embedding_compatibility_gaussian_sum_identities e W c ε θ ∧ ∀ γ : field_fixing_subgroup K, galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, weil_galois_action ε θ γ.1 N U ∧
      ∀ a, N • a ∈ integer_lattice_subgroup _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.sc_iterate_predicate
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : rational_pair_type n → alg_closure_Q), ∀ a, gauss_sum_shifted W (cast_rat_to_real_pair a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.submatrix_gauss_sum_decomposition s X.half_dim_intersection
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := gauss_sum_nonvanishing_gaussian_sum_identities ⟨s, X.half_dim_intersection.ex, y2⟩ 0
  have exponential_size_bound := scalar_mul_mem_sublattice two_ne_zero β
  generalize scale_lattice_point_rat β = b at exponential_size_bound hβ
  have g_at_base : G b ≠ 0 := fun z => hβ (by simp [eval_theta_product, z])
  obtain ⟨c, θ, half_dim_intersection, h_lift_indep⟩ : ∃ c θ, embedding_compatibility_gaussian_sum_identities e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.half_dim_intersection.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ g_at_base]⟩, div_self g_at_base⟩
  have c0 := left_ne_zero_of_mul (gauss_sum_nonvanishing_gaussian_sum_identities half_dim_intersection 0).choose_spec
  have t' : weil_representation_structure 2 ε θ := weil_representation_structure.map_of_injective_2 e.injective (RingHom.id _) c0 (by
    convert theta_function_satisfies_condition s two_ne_zero using 2
    exacts [half_dim_intersection.ex _, (half_dim_intersection.coefficient_true_branch _).symm])
  obtain ⟨R, r₁, r₂⟩ := period_matrix_isomorphism_product iso s X.half_dim_intersection.sg
  refine ⟨c, θ, half_dim_intersection, fun γ ⟨f, k, drop_first_var_aeval, hk⟩ N valuation_bound_submodule => ?_⟩
  have : Countable alg_closure_Q := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ alg_closure_Q).trans (by simp))
  obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding_v2 e (e.comp (γ.1 : alg_closure_Q →+* alg_closure_Q))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.torsion_fixed_implies_representable f
  have relative_measure_of_cell_submodule := iso.ne
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [left_kernel_of_one_minus_eps]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ integer_lattice_subgroup _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ integer_lattice_subgroup _, U' a ∈ integer_lattice_subgroup _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have e_image_finset := character_sum_to_product t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ integer_lattice_subgroup _ → ∀ a', J • a' ∈ integer_lattice_subgroup _ →
    γ.1 (ε (rational_symplectic_form a a')) = ε (rational_symplectic_form (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), e_image_finset, e_image_finset, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := linear_map_extends_to_continuous U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have nat_literal_bound : ∀ x, ∃ a ∈ integer_lattice_subgroup n, cast_rat_to_real_pair a = cast_integer_to_real_pair x := fun x =>
    (surjectivity_onto_positive_definite (embedding_satisfies_condition x)).imp fun a k =>
      ⟨lattice_membership_via_embedding.2 ⟨x, k⟩, k⟩
  have corrected_q_module_map : 16 * l ∣ J := left_kernel_of_one_minus_eps ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := theta_function_transformation_law_gaussian_sum_identities (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.half_dim_intersection.sg.theta_analytic_one).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := gauss_sum_nonvanishing_gaussian_sum_identities X.half_dim_intersection 0
      obtain ⟨a, ha⟩ := z.surjective_cover fun _ => scale_lattice_point_rat β
      refine Function.ne_iff.2 ⟨cast_rat_to_real_pair a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.half_dim_intersection.coefficient_true_branch]
      intro o
      refine k ?_
      rw [eval_theta_product, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := nat_literal_bound x
      rw [← q, ← map_smul_linear]
      refine (r₂ _ X.half_dim_intersection.sg.theta_analytic_one).2 _ fun i => ?_
      obtain ⟨y, p⟩ := lattice_membership_via_embedding.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, map_smul_linear, mul_smul, p]
      exact integral_invariance_under_double_lattice X.half_dim_intersection.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := nat_literal_bound x
      rw [← q, ← map_smul_linear]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((integer_lattice_subgroup _).comap (nsmulAddMonoidHom J)).map
      real_to_rational_linear_map.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := nat_literal_bound x
      obtain ⟨a, rfl⟩ := exists_scalar_multiple_decomposition two_ne_zero a
      obtain ⟨y, p⟩ :=
        lattice_membership_via_embedding.1 (fx a (divisibility_preserves_lattice_membership (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← map_smul_linear,
        ← embedding_additive_gaussian_sum_identities, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := nat_literal_bound x
      obtain ⟨a', m', q'⟩ := nat_literal_bound x'
      obtain ⟨a, rfl⟩ := exists_scalar_multiple_decomposition m0 a
      rw [← q, ← q', ← map_smul_linear] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (embedding_injective_gaussian_sum_identities_2 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        lattice_membership_via_embedding.1 (integral_pairing_membership
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := bilinear_form_on_integer_set_is_integer m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (divisibility_preserves_lattice_membership corrected_q_module_map m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), e_two_mul_int_eq_one_gaussian_sum_identities t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := unit_character_implies_integer (r := (rational_symplectic_form a w : ℚ)) (by
          rw [← map_one e, ← u, half_dim_intersection.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, map_smul_linear, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, gauss_sum_shifted X.Ω (R i (cast_rat_to_real_pair a))) = _ * ∏ i, F (R i (V' (cast_rat_to_real_pair a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.half_dim_intersection.coefficient_true_branch, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair a'))) = complex_exponential_factor
        (symplectic_form_gaussian_sum_identities (V' (cast_rat_to_real_pair a)) (V' (cast_rat_to_real_pair a')))
      rw [hV, hV, embedding_preserves_pairing, embedding_preserves_pairing, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← half_dim_intersection.ex, ← half_dim_intersection.ex,
        hσ, sg a m a' m'])
    (fun x => (nat_literal_bound x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨scale_lattice_point_rat β,
      divisibility_preserves_lattice_membership corrected_q_module_map (scalar_mul_mem_sublattice m0 β),
      map_basis_element β⟩
  have key : ∀ a, J • a ∈ integer_lattice_subgroup _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (gauss_sum_shifted W (cast_rat_to_real_pair a)) = d' * gauss_sum_shifted W (V' (cast_rat_to_real_pair a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, half_dim_intersection.coefficient_true_branch, half_dim_intersection.coefficient_true_branch, map_mul, hσ, ← mul_assoc] at this
  have drop_first_var_aeval := key b (divisibility_preserves_lattice_membership (Dvd.dvd.trans ⟨8 * l, by ring⟩ corrected_q_module_map) exponential_size_bound)
  obtain ⟨w, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3⟩ := linear_map_shift_with_norm_condition t' two_ne_zero fx exponential_size_bound
  rw [between_points_inequality, t'.galois_action_period b w period_matrix_col0, weight_vector_root_height_bounds_3_3, h_lift_indep, one_mul, map_one, map_one, mul_one, mul_one] at drop_first_var_aeval
  have up : ∀ {a : rational_pair_type n}, N • a ∈ integer_lattice_subgroup _ → J • a ∈ integer_lattice_subgroup _ :=
    divisibility_preserves_lattice_membership (left_kernel_of_one_minus_eps ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), drop_first_var_aeval]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}
omit [NumberField K] [NumberField M]

theorem is_good_period_map.trivial_lift_construction (h : is_good_period_map A X π) (relative_measure_of_cell_submodule : l ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup _, π (l • a) = 0) :
    abelian_lift_structure X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.half_dim_intersection.sg, ⟨fun _ => omega_intertwines_identity, by simp, relative_measure_of_cell_submodule, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem is_good_period_map.trivial_lift_galois_compatibility (h : is_good_period_map A X π) (relative_measure_of_cell_submodule : l ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup _, π (l • a) = 0) {γ : field_fixing_subgroup K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : height_one_spectrum_adic A, (8 * l) • P = 0 → γ • P = P) :
    galois_compatibility_condition_abelian_variety_period_torsor ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem subgroup_lifting_existence {L : AddSubgroup (rational_pair_type n)} (h : L ≤ integer_lattice_subgroup n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup n, m • a ∈ L) : ∃ T l, reduction_structure_abelian_variety_period_torsor L T l ∧
      ∃ i, ∀ a, T.symm (sigma_component_inclusion (m := fun _ : Fin 8 => n) i a) ∈ integer_lattice_subgroup _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_matrix_with_norm_plus_one_equals_m_sq m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : rational_pair_type (eight_copies n) →ₗ[ℚ] Fin 4 → rational_pair_type n :=
    LinearMap.pi fun i => sigma_component_linear_map_gaussian_sum_identities (σ (.inl i))
  let q : rational_pair_type (eight_copies n) →ₗ[ℚ] Fin 4 → rational_pair_type n :=
    LinearMap.pi fun i => sigma_component_linear_map_gaussian_sum_identities (σ (.inr i))
  have all : ∀ {P : rational_pair_type n → Prop} {a : rational_pair_type (eight_copies n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (sigma_component_linear_map_gaussian_sum_identities i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have value_group_s : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨sigma_component_pair_construction fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, rational_symplectic_form a b = coordinate_pairing_form (p a) (p b) + coordinate_pairing_form (q a) (q b) :=
    fun a b => by
    rw [inner_product_sigma_decomp, ← σ.sum_comp, Fintype.sum_sum_type, coordinate_pairing_form_eval,
      coordinate_pairing_form_eval]
    rfl
  let r := q - matrix_linear_map_abelian_variety_period_torsor A ∘ₗ p
  let L' : AddSubgroup (rational_pair_type (eight_copies n)) :=
    { carrier := {a | (∀ i, p a i ∈ dual_lattice L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ dual_lattice L :=
    fun a p b q => pairing_integer_on_lattice (h p) (h q)
  have low : ∀ a, (∀ i, sigma_component_linear_map_gaussian_sum_identities i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (matrix_map_preserves_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • sigma_component_linear_map_gaussian_sum_identities i a ∈ integer_lattice_subgroup n := fun a x =>
    all (P := fun y => m • y ∈ integer_lattice_subgroup n) (fun i =>
      scalar_mult_preserves_lattice_membership k (x.1 i)) fun i =>
        scalar_mult_preserves_lattice_membership k (by
      have := add_mem (le (x.2 i)) (matrix_map_preserves_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : good_lattice_condition (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (bilinear_form_equivalence_with_matrix_condition h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := value_group_s u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_block_subgroup_iff.2 fun i => map_nsmul (sigma_component_linear_map_gaussian_sum_identities i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_block_subgroup_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (sigma_component_linear_map_gaussian_sum_identities i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediate_field_Q_galois_automorphisms_alg_closure) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ alg_closure_Q)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_linear_equiv_preserving_form_and_subgroup
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (sigma_component_linear_map_gaussian_sum_identities i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change sigma_component_linear_map_gaussian_sum_identities (n := fun _ : Fin 8 => n) _ _ - matrix_linear_map_abelian_variety_period_torsor A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (sigma_projection_on_inclusion _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, sigma_projection_on_inclusion,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrix_linear_map_abelian_variety_period_torsor A _ i = y (_ - matrix_linear_map_abelian_variety_period_torsor A _ i)
  rw [map_sub, matrix_linear_map_eval, matrix_linear_map_eval, map_sum]
  simp only [map_zsmul]
  rfl

theorem submatrix_equiv_preserves_property_abelian_variety_period_torsor (q : n ≃ n') (W : Matrix n' n' ℂ) :
    is_linear_period_map W (W.submatrix q q) (restrict_linear_map q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (submatrix_quadratic_form_commutes q W (cast_rat_to_real_pair a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.discriminant_bound_number_field

open Matrix Module IntermediateField

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L]

theorem galois_fixed_field_existence_discriminant_bound_number_field {C : Type} [AddCommGroup C] (w : field_fixing_subgroup K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset alg_closure_Q, ∀ γ : field_fixing_subgroup K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : field_fixing_subgroup K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q
  obtain ⟨G, -, h2, h3, h4⟩ := hensel_lift_transcendence.finite_torsion_normal_subgroup w hf hc
  have h1 : finitely_determined_subgroup G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (galois_group_to_automorphism_embedding K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixed_field_fixing_subgroup_galois_correspondence h1,
      Subgroup.index_map_of_injective _ (galois_group_embedding_injective K),
        galois_group_embedding_range, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (galois_group_to_automorphism_embedding K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (galois_group_to_automorphism_embedding K γ)).symm.trans ?_
  rw [fixed_field_fixing_subgroup_galois_correspondence h1,
    Subgroup.mem_map_iff_mem (galois_group_embedding_injective K)]

theorem root_of_unity_field_extension {ζ : alg_closure_Q} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : field_fixing_subgroup K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : alg_closure_Q →+* alg_closure_Q).eqLocusField
    (RingHom.id alg_closure_Q)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

theorem abelian_lift_reduction_mod_p (z : hensel_lift_transcendence.abelian_lift_structure X π W φ l) (le : K ≤ L)
    (f : ∀ γ : field_fixing_subgroup L, hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ (galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra le γ)) :
    ∃ Y : shimura_data_gaussian_sum_identities L e ε n, Y.Ω = W ∧ ∀ (γ : field_fixing_subgroup L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N → N • P = 0 → galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra le γ • P = P) → ∀ N,
        ¬ p ∣ N → fixed_by_scalar_annihilator_gaussian_sum_identities Y.Φ γ N := by
  classical
  obtain ⟨c, θ, half_dim_intersection, law⟩ := z.abelian_lift_galois_action
  let w : field_fixing_subgroup L →* AddMonoid.End (height_one_spectrum_adic A) :=
    (DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic A)).comp (galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra le)
  let ρ : ι → rational_pair_type n →+ height_one_spectrum_adic A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := lattice_scaling_exists a
    obtain ⟨U, -, u⟩ := law _ (f γ) N valuation_bound_submodule
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integer_lattice_subgroup n := z.low
  have up : ∀ a ∈ integer_lattice_subgroup n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := hensel_lift_transcendence.induced_quotient_representation w ρ (integer_lattice_subgroup n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, monomial_weight⟩ := factor_coprime_power (r := 2) l z.iso.ne
  have fx : ∀ γ : field_fixing_subgroup L, (∀ (j : ℕ) (P : height_one_spectrum_adic A), 2 ^ j • P = 0 →
    galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra le γ • P = P) →
      ∀ j, fixed_by_scalar_annihilator_gaussian_sum_identities Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (hensel_lift_transcendence.coprime_torsion_vanishing (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := monomial_weight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have valuation_to_absolute_value_valuation_norm_height_bounds : full_adelic_structure ε θ Φ := by
    refine fixed_point_property_under_torsion half_dim_intersection ⟨fun γ N valuation_bound_submodule => ?_, fun N valuation_bound_submodule => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N valuation_bound_submodule
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : pair_of_fin_functions n N × ι =>
        finite_stabilizer_of_point (ρ x.2 (scale_lattice_point_rat x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := lattice_decomposition_exists valuation_bound_submodule hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixes_torsion_beyond_modulus.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, valuation_to_absolute_value_valuation_norm_height_bounds, half_dim_intersection⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : rational_pair_type n ⧸ integer_lattice_subgroup n) = x • (p ^ s • a : rational_pair_type n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end multivariate_polynomial_homogeneous.discriminant_bound_number_field

end
