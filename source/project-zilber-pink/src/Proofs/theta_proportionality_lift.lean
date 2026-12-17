import Proofs.teichmuller_lift_congruence_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (transcendental_witness refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat Over bool_eq total_variable_type)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : good_tuple_structure_polynomial_representation_and_determinant_solvers C p} {d : ℕ} {a b : refined_local_solution_data e.v C e.s 3} {α β : sq_matrix D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : sq_matrix e.s.N e.v.V} {y y' : vec_2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {is_pull_family : (B →+* e.v.V) → vec_2 D.n ℝ → sq_matrix D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def transcendence_flatness_framework : Set (sq_matrix D.n ℚ) := {β | ∃ γ ∈ D.tag_of 3, ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (e.δ * map_int_to_rat γ.1)}
variable (a x y k β) in
def differential_matrix_data : Prop := β ∈ complex_matrix_G.theta_submodule D p 3 e.δ ∧ ∃ E E', a.is_pull_family x y E ∧ a.is_pull_family (e.σ'.comp x) (transpose_2 β y) E' ∧
  (p : ℂ) • (E' * le_pow_base_bound β) = matrix_map_subtype e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def beta_representation_prop : Prop := ∃ γ ∈ D.tag_of 3, ∀ β ∈ complex_matrix_G.theta_submodule D p 3 e.δ, complex_matrix_G.near_frobenius_condition e.v C y (transpose_2 β y) → ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (e.δ * map_int_to_rat γ.1)
variable (e) in
structure quaternion_structure : Prop where
  ext : ∃ h : weight_decomposition_data.algebra_extension_step, extract_witness_from_existential_bounded_field_degree_framework h e.toapprox_condition_A < p
  sec : weight_decomposition_data.def_covering_existence
  jacobian_unit_implies_separation : jacobian_det_unit_implies_separation
  symmetric_complement_splitting : jacobian_nonvanishing_mod_p
  jet_universe_contains_special_set : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → multiplier_structure D D d α → exists_relation_scaling a x α k → ∃ α' β, multiplier_structure D D d α' ∧ β * α = α' * e.δ ∧ type_one_condition D β ∧
    differential_matrix_data a β x k (transpose_2 α e.c)
  energy_vector : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = weight_condition_commute_frobenius p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, total_variable_type a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.is_pull_family x y E → IsUnit (x r) → beta_representation_prop e y
  hh : transcendence_flatness_framework e ⊆ complex_matrix_G.theta_submodule D p 3 e.δ
theorem theta_nonvanishing_teichmuller_lift_congruence (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem theta_proportionality (matrix_block_embedding : matrix_degree_bounded.weight_pair_condition a ι is_pull_family g κ ε i (transcendence_flatness_framework e)) (o : is_pull_family x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (transpose_2 β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, matrix_block_embedding.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : total_variable_type a i f)
include co
theorem exists_specialized_factorization (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.is_pull_family ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := theta_nonvanishing_teichmuller_lift_congruence (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, congruence_inverse_group_action_mul c o⟩
theorem theta_ratio_nonunit_implies_relation (o : a.is_pull_family x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : complex_matrix_G.near_frobenius_condition e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using nonunit_iff_valuation_lt_one.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (matrix_block_embedding : matrix_degree_bounded.weight_pair_condition a ι is_pull_family g κ ε i (transcendence_flatness_framework e))
include matrix_block_embedding
theorem proportional_entries_from (o : is_pull_family x' y β) (o' : a.is_pull_family ψ (transpose_2 β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := theta_proportionality matrix_block_embedding o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem exists_beta_in (o : a.is_pull_family (x'.comp ι) y E) : ∃ β ∈ transcendence_flatness_framework e, is_pull_family x' y β ∧ ∀ γ ∈ D.tag_of 3, is_pull_family x' y (int_vec_to_rat γ * β) :=
  (matrix_block_embedding.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) gamma_map_mul_inverse).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem beta_characterization_via_ring_hom (t : quaternion_structure e) (u : beta_representation_prop e y) (c : differential_matrix_data a β x k y) :
    β ∈ transcendence_flatness_framework e ∧ ∀ x', RingHom.comp x' ι = x → (weight_decomposition_data.height_growth_structure ι g i (f · ^ p) x' ↔ is_pull_family x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => nonunit_iff_valuation_lt_one.2 (by simpa [e.sigma_is_unit.2] using e.sigma_is_unit.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (theta_ratio_nonunit_implies_relation co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (proportional_entries_from co matrix_block_embedding w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := exists_beta_in matrix_block_embedding o
  obtain ⟨s, r⟩ := theta_proportionality matrix_block_embedding o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (convergence_from o).choose_spec.1
  obtain ⟨l, n₂⟩ := theta_nonvanishing_teichmuller_lift_congruence (C := C) X₂
  have n₃ : C.θ 3 (transpose_2 β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (theta_ratio_nonunit_implies_relation co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show int_vec_to_rat _ = _ * map_int_to_rat _ from character_mul_homomorphism _ γ₂, inv_mul_cancel_right] at this
omit co matrix_block_embedding

theorem integrality_transfer_through_injective_map {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : matrix_degree_bounded.is_algebraic_over_subring_closure_adic_valuation_splitting a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, weight_decomposition_data.polynomial_data_structure η (ψ z)) : weight_decomposition_data.polynomial_data_structure η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem ring_hom_agreement_on_vanishing_elements (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : p_adic_complete_regular p S) {ξ index_map_2 : a.R →+* S} (h : cell_lifting_data (.span {(p : S)}) ξ index_map_2) {z}
    (u : ∀ i, a.d i z = 0) : index_map_2 z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (lift_condition_for_members (φ := .id _) (G := 0) m).strict_fderiv_matrix_exp Fact.out (prime_span_is_prime (e := e) c) h
  exact (weight_decomposition_data.differential_matrix_data.bound_by_million_times_m_plus_one _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem det_is_involution {z : sq_matrix e.s.N e.v.V} (h : L.parabolic_automorphism_structure e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (matrix_map_subtype e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.parabolic_automorphism_structure.transpose_relation (g := matrix_map_subtype e z) (fun v => by
    simpa using map_congruence e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.h_mu_property _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι is_pull_family g i f) in
def has_relatively_compact_range (b : refined_local_solution_data e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : sq_matrix e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → sq_matrix e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', is_pull_family x' y β → a.is_pull_family (x'.comp ι) y E →
    a.is_pull_family ψ (transpose_2 β y) E' → ((p : ℂ) ^ ε) • (E' * le_pow_base_bound β) = matrix_map_subtype e (∑ k, x' (u k) • (w k).map ψ) * E
theorem existence_of_specialization_data (t : quaternion_structure e) (m : a ∈ e.𝒜 3) (co : total_variable_type a i f) (matrix_block_embedding : matrix_degree_bounded.weight_pair_condition a ι is_pull_family g κ ε i (transcendence_flatness_framework e)) (cg : matrix_degree_bounded.witness_condition_for_pair a a ι is_pull_family g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ matrix_degree_bounded.good_point_structure_analytic_rigidity_jet_transfer a b h η ∧ has_relatively_compact_range a i f ι is_pull_family g b η φ G ∧ (prod_pow_units b φ G).base_change_data p e.H e.μ ⊤ ∧ strict_weight_vanishing e.H e.μ G ∧
      (∀ x k, growth_bound_structure b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, weight_decomposition_data.polynomial_data_structure η (φ (b.t i))) ∧ ∀ i j, weight_decomposition_data.polynomial_data_structure η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, fiber_norm_scaling, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, neg_ones_matrix⟩ := t.symmetric_complement_splitting p _ _ _ _ hp (t_is_divisible_by_p m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, growth_bound_structure a x k → IsUnit (x r) → ∃ y β, differential_matrix_data a β x k y ∧ β ∈ transcendence_flatness_framework e ∧
      ∀ x', RingHom.comp x' ι = x → (weight_decomposition_data.height_growth_structure ι g i (f · ^ p) x' ↔ is_pull_family x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.jet_universe_contains_special_set a m x d α k c u o; ⟨_, β, w, beta_characterization_via_ring_hom co matrix_block_embedding t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, lie_subalgebra_construction, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp prime_in_base_ring (p_prime_in_ring m) e.v.lt matrix_block_embedding.1 matrix_block_embedding.2.1 matrix_block_embedding.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := exists_beta_in matrix_block_embedding o
    obtain ⟨s, q⟩ := theta_proportionality matrix_block_embedding o₂
    exact (theta_nonvanishing_teichmuller_lift_congruence (C := C) ((t.hh h).1.2.1.2 y (convergence_from o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).unit_avoidance_subset (p_prime_in_ring m) fiber_norm_scaling) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (matrix_block_embedding.2.2.2.2.1 x y E w β c)
  have param_b_n_k_exp := fun d => ((p_prime_in_ring m).dvd_or_dvd d).elim lie_subalgebra_construction fun d => ((p_prime_in_ring m).dvd_or_dvd d).elim neg_ones_matrix fiber_norm_scaling
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ param_b_n_k_exp
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have bounded_of_succ : ∀ x k, growth_bound_structure b x k → growth_bound_structure a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, joint_condition_transfer m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := sc _ η prime_in_base_ring un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (bounded_of_succ x), un.2.2.map x⟩, u.2⟩
  have := b.exists_compl_x
  have project_onto_lie_g := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨etale_and_subring, relation_B_unique⟩ := t.jacobian_unit_implies_separation p _ _ _ _ hp (t_is_divisible_by_p m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((lift_condition_for_members (φ := .id _) (G := 0) m).error_bound_for_injective_evaluation project_onto_lie_g (b.d i) _).trans (by
      simp [prod_pow_units, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := lift_exists_teichmuller_lift_congruence m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := etale_and_subring _ _ b.exists_compl_x project_onto_lie_g φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, growth_bound_structure b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, differential_matrix_data a β (x.comp η) k y ∧ is_pull_family (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (bounded_of_succ x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (cancellation_mod_three x ⟨⟨k, bounded_of_succ x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := proportional_entries_from co matrix_block_embedding w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨relation_B_unique _ _ _ e.pad.2.toIsHausdorff (Z_satisfies_relation l (reflexivity_of_relation _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 p_is_nonunit prime_in_base_ring fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨abs_le_one_cases, main_result_step_three, linear_bound_coefficient⟩ := c2 _ s (φ.comp η) b.list_to_fin_function inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨g_bound, g₀, q₀⟩ := t.energy_vector
  have h_mu_property := e.K.h_mu_property _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, growth_bound_structure b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (matrix_congruence_left_cancellation o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').divisibility_lift_from_elements e.pad.1 p_is_nonunit _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, h_mu_property.commute_with_element (quotient_ker_map_first (o.gamma_in_level3_implies_L_property m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, weight_condition_commute_frobenius, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (weight_condition_commute_frobenius p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, weight_condition_commute_frobenius, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := weight_condition_commute_frobenius p e.H e.μ _ * of z with hG
  have ad_scaling_real_extended := b.list_to_fin_function.pow ε'
  have v3 : ∀ x k, growth_bound_structure b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [regular_scalar_cancellation (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (bounded_det_F (o.gamma_in_level3_implies_L_property m').1)]
  have scalar_mul_preserves_valuation : L.parabolic_automorphism_structure e.H.L (of z) := regular_element_ideal_membership (modulus_exponent_shifted.power_bounds e.toapprox_condition_A) b.list_to_fin_function fun y => regular_scalar_cancellation ad_scaling_real_extended (regular_scalar_cancellation ad_scaling_real_extended (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← main_result_step_three y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have combine_tori : ∀ (d : jacobian_criterion_structure b.R) (j : ℕ) (M : sq_matrix e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, good_dim, -, -, -, h_depends⟩ := e.p_adic_norm_formula p _ _ _ hp (t_is_divisible_by_p m)
  have nat_log_eval := (h_depends _ η _ ⟨prime_in_base_ring, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have h_dim_eval := (e.p_adic_norm_formula p _ _ _ hp (t_is_divisible_by_p m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (p_prime_in_ring m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (matrix_block_embedding.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := lift_exists_teichmuller_lift_congruence m
  have a2 := fun r h => integrality_transfer_through_injective_map (ψ := φ.comp η) (r := r) nat_log_eval h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact ring_hom_agreement_on_vanishing_elements m prime_in_base_ring (lift_congruence_comp (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, param_b_n_k_exp, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, existence_bound_nat_param, v2, c1⟩, lift_verification_with_data m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 p_is_nonunit prime_in_base_ring fun x ⟨k, o⟩ => ?_)), scalar_mul_preserves_valuation⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => regular_scalar_cancellation ad_scaling_real_extended ?_,
    fun i j q => ad_scaling_real_extended.left ((congrFun₂ v2 i j).symm.trans (by simp [galois_equiv_iff.1 abs_le_one_cases i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero ad_scaling_real_extended.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine det_is_involution (fun v => by simpa using map_congruence x (c := 1) (fun x => (one_smul _ _).trans (scalar_mul_preserves_valuation x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((bounded_det_F (map_weight_support_and_adic_conditions_3 (o.gamma_in_level3_implies_L_property m').1 e.σ')).isRegular.mul g_bound).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (linear_bound_coefficient (b.d j))
    simp only [smul_add, ← combine_tori, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, combine_tori, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
