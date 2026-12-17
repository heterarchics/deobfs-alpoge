import Mathlib.Data.Matrix.ColumnRowPartitioned
import Proofs.eventually_large_m_approximation
import Proofs.place_finiteness_galois
import Proofs.galois_torsion_period
import Proofs.weighted_homogeneous_eval
import Proofs.cone_point_polynomial_vanishing

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : alg_closure_Q →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem exists_additive_map (h : analytic_theta_conditions e Λ f) {g : RingAut alg_closure_Q}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, ring_aut_scalar_relation f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', ring_aut_scalar_relation f σ z w ∧ ring_aut_scalar_relation f σ z' w' ∧
        ring_aut_scalar_relation f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, ring_aut_compatible_with_phi f σ φ := by
  have ex : ∀ z, ∃ w, ring_aut_scalar_relation f σ z w :=
    fun z => h.algebraic_dependence_implies_scalar_image (fun n =>
    ring_aut_scalar_nonzero h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.torsion_points_dense (continuous_eval2_mvpolynomial
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hc, eval_homogeneous_scaling_galois_evaluation_ideal_2 e hp, k, mul_zero, map_zero])
      rw [multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, ring_aut_scalar_relation f σ (z 0) (w 0) →
    ring_aut_scalar_relation f σ (z 1) (w 1) →
      ring_aut_scalar_relation (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine ring_aut_induces_quotient_map h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, boolean_component_weight⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := ring_aut_preserved_by_linear_map (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (ring_aut_scalar_mod_lattice h boolean_component_weight).2
    ((ring_aut_scalar_mod_lattice (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) boolean_component_weight b)).1 k 0
      trivial)

theorem exists_embedding_construction (h : analytic_theta_conditions e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (surjective_cover : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : field_fixing_subgroup K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : field_fixing_subgroup K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      ring_aut_scalar_relation f σ (r a) (r a')) :
    ∃ (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (c u : _) (π : Q ⧸ L →+ height_one_spectrum_adic A), abelian_chart_lifting_data e A c Λ f u ∧
      (∀ a : Q, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.main_existence_with_galois_condition K fun σ s => by
    obtain ⟨g₀, h₀⟩ := two_embeddings_differ_by_automorphism e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : field_fixing_subgroup K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine exists_additive_map h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := surjective_cover z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := surjective_cover w n n0 m
      obtain ⟨b', rfl⟩ := surjective_cover w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.membership_iff_scalar_condition (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ height_one_spectrum_adic A := .mk' j fun a b => evaluation_map_injective_galois_evaluation_ideal A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have ring_int_embedding : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (evaluation_map_injective_galois_evaluation_ideal A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (ring_int_embedding a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      evaluation_map_injective_galois_evaluation_ideal A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((ring_int_embedding a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P)
    obtain ⟨a, rfl⟩ := surjective_cover z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, evaluation_map_injective_galois_evaluation_ideal A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := extend_ring_aut_to_omega e g.1
    rw [← q]
    exact (hj a').trans ((k.galois_action_proportionality s (hj a) _).2 (co g σ s a a' q.symm)).symm

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

open Matrix
variable {g : ℕ} {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q} {L : intermediate_field_Q_galois_automorphisms_alg_closure}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : rational_pair_type (Fin g) → alg_closure_Q} {Φ : multivariate_ideal_membership.quotient_endomorphism_type L (Fin g)}

noncomputable def polarization_subgroup (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => shifted_momentum Ω (cast_integer_to_real_pair l)) fun l l' => by
    rw [lattice_map_additive_gaussian_sum_identities, bilinear_form_additive_gaussian_sum_identities]).range

theorem hermitian_form_evaluation (h : embedding_compatibility_gaussian_sum_identities e Ω c ε θ) (a : rational_pair_type (Fin g))
    (b : pair_of_fin_functions (Fin g) 4) :
    gauss_sum_eval_scaled 4 Ω (cast_rat_to_real_pair a) b = c * e (weil_summand 4 ε θ a b) := by
  rw [← eval_simplify_m, weil_summand, weil_summand, map_mul, h.ex, h.sc_nnreal, mul_left_comm]

theorem form_proportional_to_exponential (h : embedding_compatibility_gaussian_sum_identities e Ω c ε θ)
    (a : rational_pair_type (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    gauss_sum_full_term 4 Ω (shifted_momentum Ω (cast_rat_to_real_pair a)) = t • fun b =>
      e (weil_summand 4 ε θ a b) := by
  have k := h.sg.gaussian_expansion 4 (cast_rat_to_real_pair a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (complex_exp_never_zero _)) fun z : c = 0 =>
    h.sg.even_degree_nonvanishing (m := 4) (by decide)
    four_ne_zero (cast_rat_to_real_pair a) (funext fun b => by
      rw [hermitian_form_evaluation h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (complex_exp_never_zero _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (hermitian_form_evaluation h a)

theorem lattice_divisibility_implies_membership (h : valid_kahler_potential Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ polarization_subgroup Ω) :
    ∃ a, shifted_momentum Ω (cast_rat_to_real_pair a) = z := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := surjectivity_onto_positive_definite (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem form_preserves_polarization_subgroup (h : embedding_compatibility_gaussian_sum_identities e Ω c ε θ) :
    analytic_theta_conditions e (polarization_subgroup Ω) (gauss_sum_full_term 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨Λ, m, k⟩ := lattice_and_ring_hom_property h.sg
  obtain rfl : Λ = polarization_subgroup Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((polarization_subgroup Ω).comap (P : phase_space_pair (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.derivative_injectivity, k.q_bounded_closed_is_compact, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := lattice_divisibility_implies_membership h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := form_proportional_to_exponential h a
  exact ⟨t, _, ht⟩

theorem existence_of_injective_homomorphism (h : embedding_compatibility_gaussian_sum_identities e Ω c ε θ)
    (co : multivariate_ideal_membership.nondegenerate_action_condition ε θ Φ) :
    ∃ (A : proper_integral_group_object_etale_derivations_galois_spectrum L) (d u : _) (π : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup
      (Fin g) →+ height_one_spectrum_adic A),
      abelian_chart_lifting_data e A d (polarization_subgroup Ω) (gauss_sum_full_term 4 Ω) u ∧
        (∀ a : rational_pair_type (Fin g),
        additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl (π a) = u (shifted_momentum Ω (cast_rat_to_real_pair a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  refine exists_embedding_construction (form_preserves_polarization_subgroup h) (.mk' (fun a =>
    shifted_momentum Ω (cast_rat_to_real_pair a)) fun a b => by
    rw [← bilinear_form_additive_gaussian_sum_identities]
    refine congrArg (shifted_momentum Ω) ?_
    ext <;> simp [cast_rat_to_real_pair]) (fun a =>
      ?_) (lattice_divisibility_implies_membership h.sg) lattice_scaling_exists Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans lattice_membership_via_embedding.symm
    change shifted_momentum Ω _ = shifted_momentum Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := form_proportional_to_exponential h a
    obtain ⟨t', t0, ht'⟩ := form_proportional_to_exponential h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (gauss_sum_full_term 4 Ω (shifted_momentum Ω (cast_rat_to_real_pair a)) b) = _ *
      gauss_sum_full_term 4 Ω (shifted_momentum Ω (cast_rat_to_real_pair a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem existence_of_shimura_galois_module {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e} (t : is_good_matrix_data A Ω j)
    (hε : ∀ t, e (ε t) = complex_exponential_factor t) :
      ∃ (M : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField M) (X : shimura_data_gaussian_sum_identities M e ε (Fin g)) (π : _),
      is_good_period_map A X π ∧ X.Ω = Ω ∧ ∀ a,
        additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl (π a) = j (cast_rat_to_real_pair a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (i := algebraMap K alg_closure_Q) e rfl
  have inj : Function.Injective io := base_change_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : abelian_variety_eval A e} (q : n • y = 0) : ∃ P, io P = y :=
    torsion_element_lifts_etale_derivations_galois_spectrum
      (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl z q
  have tor : ∀ {n} {a : rational_pair_type (Fin g)}, n • a ∈ integer_lattice_subgroup _ →
    (m * n) • j (cast_rat_to_real_pair a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (scalar_mult_lattice_equiv.2 ha)
  choose π₀ hπ using fun a : rational_pair_type (Fin g) => show ∃ y, io y = j (lattice_to_module_hom g a) by
    obtain ⟨n, n0, hn⟩ := lattice_scaling_exists a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (cast_rat_to_real_pair a) := hπ
  have fx (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ (abelian_variety_eval A e) :=
    { toFun σ := (galois_twist_eval A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id ℂ) ≫ P.to_left_component = _
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum])
      map_mul' σ τ := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.to_left_component =
          spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (τ.1 : ℂ →+* ℂ) ≫ P.to_left_component
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]) }
  have product_gaussian_measure (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (ν : field_fixing_subgroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := additive_monoid_hom_to_obj.ext (by
    change spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ _ =
      spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (ν.1 : alg_closure_Q →+* alg_closure_Q) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, spec_map_comp_etale_derivations_galois_spectrum]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, half_dim_intersection, lc, hΦ⟩ :=
    galois_equivariance_lattice.motive_structure.existence_of_number_field_extension_and_map (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finite_stabilizer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := automorphism_descends_to_subfield e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.ring_aut_action_preserves_structure (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((half_dim_intersection.ex r).trans (hε r).symm)
  have gal_action_on_points (γ : field_fixing_subgroup M) (σ : field_fixing_subgroup K) (q : σ.1 = γ.1) (a a' : rational_pair_type (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := extend_field_automorphism_to_complex e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, product_gaussian_measure _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.uniform_torsion_invariance_affine_main K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, galois_equivariance_lattice.torsion_action_trivial_implies_fixed half_dim_intersection c0 lc
    ⟨max m' (max m 2), ?_⟩, half_dim_intersection⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, gal_action_on_points, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, q_times_H1_times_exp_le_H1_pi⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine gal_action_on_points γ (flatness_restrict le γ) rfl a a (additive_monoid_hom_to_obj.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ q_times_H1_times_exp_le_H1_pi (π a).to_monoid_hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg additive_monoid_hom_to_obj.to_monoid_hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact image_lattice_equiv.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, valuation_bound_submodule, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := divisibility_lift_differentiable_lattice_structure valuation_bound_submodule.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem polarization_map_from_integer_vector (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    shifted_momentum Ω (cast_integer_to_real_pair (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, shifted_momentum]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem existence_with_torsion_condition {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ additive_monoid_hom_to_obj A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : topological_krull_dim_nat_etale_derivations_galois_spectrum A = g) (x : uniformizable_at_zero (U := U) t u) (s : valid_kahler_potential Ω)
      (valuation_bound_submodule : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField M) (X : shimura_data_gaussian_sum_identities M e ε (Fin g)) (π : _),
      is_good_period_map A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K alg_closure_Q) = σ ∧ ∀ a ∈ integer_lattice_subgroup _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : alg_closure_Q →+* ℂ, e.comp (algebraMap K alg_closure_Q) = σ := by
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K alg_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : alg_closure_Q →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : alg_closure_Q →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => adjoin_membership_in_base_field e (x := complex_exponential_factor t)
    (let _ := e.toAlgebra; (algebraic_over_rationals t).tower_top alg_closure_Q)
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  let j : phase_space_pair (Fin g) →+ abelian_variety_eval A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ shifted_momentum Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ lattice_subgroup_generated_by_integer_cast g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← polarization_map_from_integer_vector]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := existence_of_shimura_galois_module (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← polarization_map_from_integer_vector, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, valuation_bound_submodule, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => base_change_map_injective A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (image_lattice_equiv.2 z)]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}

theorem uniform_congruence_modulus [NumberField K] (Y : Finset alg_closure_Q) :
    ∃ m, ∀ g : field_fixing_subgroup K, near_identity_exists m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := nonmember_places_finite_variant (N := (fixing_subgroup_galois_automorphisms_alg_closure (Y : Set alg_closure_Q)).comap
    (field_fixing_subgroup K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : theory_with_continuous_lub K => (nonempty_extension_etale_derivations_galois_spectrum w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : height_one_prime_structure (theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (e.comp (algebraMap K alg_closure_Q))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).divisibility_iff_associated _).1 ((E.divisibility_iff_associated p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem is_good_period_map.top_form_generator_spans (h : is_good_period_map A X π) (σ : field_fixing_subgroup K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := period_map_torsion h a
  obtain ⟨a', e⟩ := h.surjective_cover (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem is_good_period_map.two_power_torsion_in_image (h : is_good_period_map A X π) {j : ℕ}
    {P : height_one_spectrum_adic A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.surjective_cover P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem is_good_period_map.galois_fixes_torsion_beyond_modulus [NumberField K] [NumberField M]
    (h : is_good_period_map A X π) : ∃ m, ∀ σ : field_fixing_subgroup K, near_identity_exists m σ.1 →
    ∀ (j : ℕ) (P : height_one_spectrum_adic A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := finite_fixing_set_for_number_field M
  obtain ⟨m₁, h₁⟩ := uniform_congruence_modulus (K := K) S
  obtain ⟨m₂, h₂⟩ := X.volume_bound_measure.automorphism_separating_valuation
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := factor_coprime_power (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.two_power_torsion_in_image p
  let D : height_one_spectrum_adic A →+ height_one_spectrum_adic A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine divisibility_implies_vanishing_abelian_variety_period_torsor π D hc d (exists_scalar_multiple_decomposition (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.top_form_generator_spans σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : field_fixing_subgroup M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (galois_automorphisms_alg_closure.property_downward_closed_galois_automorphisms_alg_closure i (le_max_left ..)))⟩, rfl⟩
  have u := h.gal_action_on_points γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ galois_automorphisms_alg_closure.property_downward_closed_galois_automorphisms_alg_closure i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}

theorem existence_of_shimura_datum [NumberField K] (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (hε : ∀ t,
    e (ε t) = complex_exponential_factor t) (h : topological_krull_dim_nat_etale_derivations_galois_spectrum A = g) :
    ∃ (M : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField M) (X : shimura_data_gaussian_sum_identities M e ε (Fin g)) (π : _),
      is_good_period_map A X π := by
  obtain ⟨Ω, j, t⟩ := existence_of_abelian_variety_period_torsor A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (i := algebraMap K alg_closure_Q) e rfl
  have inj : Function.Injective io := base_change_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : abelian_variety_eval A e} (q : n • y = 0) : ∃ P, io P = y :=
    torsion_element_lifts_etale_derivations_galois_spectrum
      (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl z q
  have tor : ∀ {n} {a : rational_pair_type (Fin g)}, n • a ∈ integer_lattice_subgroup _ →
    (m * n) • j (cast_rat_to_real_pair a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (scalar_mult_lattice_equiv.2 ha)
  choose π₀ hπ using fun a : rational_pair_type (Fin g) => show ∃ y, io y = j (lattice_to_module_hom g a) by
    obtain ⟨n, n0, hn⟩ := lattice_scaling_exists a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (cast_rat_to_real_pair a) := hπ
  have fx (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ (abelian_variety_eval A e) :=
    { toFun σ := (galois_twist_eval A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id ℂ) ≫ P.to_left_component = _
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum])
      map_mul' σ τ := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.to_left_component =
          spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (τ.1 : ℂ →+* ℂ) ≫ P.to_left_component
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]) }
  have product_gaussian_measure (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (ν : field_fixing_subgroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := additive_monoid_hom_to_obj.ext (by
    change spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ _ =
      spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (ν.1 : alg_closure_Q →+* alg_closure_Q) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, spec_map_comp_etale_derivations_galois_spectrum]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, half_dim_intersection, lc, hΦ⟩ :=
    galois_equivariance_lattice.motive_structure.existence_of_number_field_extension_and_map (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finite_stabilizer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := automorphism_descends_to_subfield e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.ring_aut_action_preserves_structure (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((half_dim_intersection.ex r).trans (hε r).symm)
  have gal_action_on_points (γ : field_fixing_subgroup M) (σ : field_fixing_subgroup K) (q : σ.1 = γ.1) (a a' : rational_pair_type (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := extend_field_automorphism_to_complex e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, product_gaussian_measure _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.uniform_torsion_invariance_affine_main K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, galois_equivariance_lattice.torsion_action_trivial_implies_fixed half_dim_intersection c0 lc
    ⟨max m' (max m 2), ?_⟩, half_dim_intersection⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, gal_action_on_points, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, q_times_H1_times_exp_le_H1_pi⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine gal_action_on_points γ (flatness_restrict le γ) rfl a a (additive_monoid_hom_to_obj.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ q_times_H1_times_exp_le_H1_pi (π a).to_monoid_hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg additive_monoid_hom_to_obj.to_monoid_hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact image_lattice_equiv.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, valuation_bound_submodule, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := divisibility_lift_differentiable_lattice_structure valuation_bound_submodule.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

end
