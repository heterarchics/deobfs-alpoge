import Proofs.valuation_ring_lift
import Proofs.graded_algebra_evaluation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure nonvanishing_existence valuation_uniqueness_implies_alpha_existence)

section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, transcendental_witness p → Prop} {N : ℕ}
theorem valuation_from_predicate (h : holds_for_all_large_primes_def P) : group_action_analytic_solution fun p v => P p v.V := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l _ _ => a.2 p b c V l⟩⟩
theorem prime_predicate_of (h : contraction_like_map R) : group_action_analytic_solution R := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l l' _ => a.2 p b c V l l'⟩⟩
theorem isUnit'_monotone (h : group_action_analytic_solution R) (k : ∀ p v, p.Prime → R p v → R' p v) : group_action_analytic_solution R' :=
  h.imp fun _ a => ⟨a.1, a.2.imp fun _ b => ⟨b.1, fun p c d V l l' s => k p _ c (b.2 p c d V l l' s)⟩⟩
theorem finite_index_pi {ι : Type} [Finite ι] {R : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, group_action_analytic_solution (R i)) : group_action_analytic_solution fun p v => ∀ i, R i p v := by
  choose K f N a b using h
  have := Fintype.ofFinite ι
  exact ⟨⨆ i, K i, inferInstance, ∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' s i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l' fun x t => s x (le_iSup K i t)⟩
theorem isUnit'_conj (h : group_action_analytic_solution R) (k : group_action_analytic_solution R') : group_action_analytic_solution fun p v => R p v ∧ R' p v :=
  isUnit'_monotone (finite_index_pi (R := fun b : Bool => cond b R R') (Bool.rec k h)) fun _ _ _ a => ⟨a true, a false⟩
theorem not_dvd (h : 0 < N) : group_action_analytic_solution fun p _ => ¬ p ∣ N := ⟨⊥, inferInstance, N, h, fun _ _ b _ _ _ _ => b⟩
theorem finite_index_mem_valuation_subring {c : ℂ} (h : c ∈ algebraic_closure_Q_in_C) : group_action_analytic_solution fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine isUnit'_monotone (not_dvd (Int.natAbs_pos.2 d0)) fun p v hp n => by_contra fun k => ?_
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd.1 n)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) (i.smul b).tower_top
  have l := not_le.1 (mt (v.V.valuation_le_one_iff c).1 k)
  have e' : c = a * p * c + y := by
    rw [show (y : ℂ) = _ from hy, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← add_mul]; exact_mod_cast (by rw [e]; simp : c = ((a * p + b * d : ℤ) : ℂ) * c)
  refine (congrArg v.V.valuation e').symm.not_lt (v.V.valuation.map_add_lt ?_ ((v.V.valuation_le_one y).trans_lt l)) |>.elim
  rw [map_mul, map_mul]
  exact mul_lt_of_lt_one_left (one_pos.trans l) (mul_lt_one_of_nonneg_of_lt_one_right ((v.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le v.lt)
theorem finite_index_valuation_eq_one {c : ℂ} (h : c ∈ algebraic_closure_Q_in_C) (z : c ≠ 0) : group_action_analytic_solution fun _ v => v.V.valuation c = 1 := isUnit'_monotone (isUnit'_conj (finite_index_mem_valuation_subring h) (finite_index_mem_valuation_subring (inv_mem h))) fun _ v _ a =>
  ((v.V.valuation_le_one_iff _).2 a.1).antisymm ((inv_le_one₀ (v.V.valuation.pos_iff.2 z)).1 (map_inv₀ v.V.valuation c ▸ (v.V.valuation_le_one_iff _).2 a.2))
theorem finite_index_pow_mem (n : ℕ) (h : 0 < N) : group_action_analytic_solution fun p _ => ∀ j, N ^ j ∈ admissible_moduli n p :=
  isUnit'_monotone (not_dvd (N := ∏ l ∈ N.primeFactors, l * Nat.card (GL (Fin n) (ZMod l))) (Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos)) fun _ _ _ k j =>
    ⟨pow_pos h j, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, a.dvd_of_dvd_pow b, h.ne'⟩)))⟩
theorem finite_index_inter_nonempty {Q : ℕ → ValuationSubring ℂ → Prop} (h : holds_for_all_large_primes_def P) (k : holds_for_all_large_primes_def Q) : ∃ p V, P p V ∧ Q p V := by
  obtain ⟨M, a, h⟩ := h
  obtain ⟨N, b, k⟩ := k
  obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (M + N)
  obtain ⟨V, -, c⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (⊥ : Subring ℂ)) (Ideal.span {(p : (⊥ : Subring ℂ))}) fun t => by
    obtain ⟨⟨_, z, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 t).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one ⟨z, by exact_mod_cast (show (p : ℂ) * z = 1 from congrArg Subtype.val e).symm⟩
  have t : V.valuation p < 1 := V.mem_nonunits_iff.1 (c ⟨p, Ideal.mem_span_singleton_self _, rfl⟩)
  exact ⟨p, V, h p hp (Nat.not_dvd_of_pos_of_lt a (by omega)) V t, k p hp (Nat.not_dvd_of_pos_of_lt b (by omega)) V t⟩
end

section
variable {σ σ' : Type} {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ}
theorem ad_exponential_additive (c : σ) (F G : MvPowerSeries σ ℂ) : coeff (.single c 1) (F * G) =
    constantCoeff F * coeff (.single c 1) G + constantCoeff G * coeff (.single c 1) F := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp [mul_comm]
theorem frobenius_map_C (c : σ) (a : ℂ) : coeff (.single c 1) (C a : MvPowerSeries σ ℂ) = 0 := by
  classical
  rw [coeff_C, ite_eq_right (by simp)]
theorem integral_iff_mem_range_map : lifting_data_pade_approximation_main V F ↔ F ∈ (map V.subtype).range := ⟨fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩, fun ⟨G, e⟩ d => e ▸ (coeff d G).2⟩
theorem subst_preserves_integrality [Finite σ] {u : σ → MvPowerSeries σ' ℂ} (h : ∀ b, constantCoeff (u b) = 0) (a : ∀ b, lifting_data_pade_approximation_main V (u b)) (b : lifting_data_pade_approximation_main V F) :
    lifting_data_pade_approximation_main V (subst u F) := by
  obtain ⟨u, rfl⟩ : ∃ u' : σ → MvPowerSeries σ' V, u = fun b => map V.subtype (u' b) := ⟨fun b d => ⟨_, a b d⟩, rfl⟩
  obtain ⟨F, rfl⟩ := integral_iff_mem_range_map.1 b
  exact integral_iff_mem_range_map.2 ⟨_, map_subst (hasSubst_of_constantCoeff_zero fun b => Subtype.ext (h b)) _⟩
theorem automorphism_preserves_subring (h : lifting_data_pade_approximation_main V F) (u : V.valuation (constantCoeff F) = 1) : ∃ G, lifting_data_pade_approximation_main V G ∧ F * G = 1 := by
  obtain ⟨F, rfl⟩ := integral_iff_mem_range_map.1 h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((V.valuation_eq_one_iff (constantCoeff F)).2 u)).exists_right_inv
  exact ⟨_, integral_iff_mem_range_map.2 ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
theorem property_R_monotone_with_params {G : Type} [Group G] {H K : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ g ∈ H, ∃ t ∈ S, t ∈ H ∧ g * t⁻¹ ∈ K) :
    (K ⊓ H).relIndex H ≠ 0 := by
  have := (f.inter_of_left H).to_subtype
  have := Finite.of_surjective (fun t : ↥(S ∩ H) => (QuotientGroup.mk ⟨t.1, t.2.2⟩⁻¹ : H ⧸ K.subgroupOf H)) fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨t, a, b, c⟩ := h _ (inv_mem g.2)
    exact ⟨⟨t, a, b⟩, (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 c)).symm⟩
  rw [Subgroup.inf_relIndex_right]
  exact Subgroup.index_ne_zero_of_finite
def main_structure_valuation_subgroup_factorization {G G' : Type} [Group G] [Group G'] {n n' : ℕ} (μ : G →* sq_matrix n ℚ) (μ' : G' →* sq_matrix n' ℚ) (φ : Matrix (Fin n) (Fin n') ℚ) (Δ : Subgroup G) :
    Subgroup G' where
  carrier := {g | ∃ η ∈ Δ, μ η * φ = φ * μ' g}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, mul_mem a b, by rw [map_mul, map_mul, Matrix.mul_assoc, f, ← Matrix.mul_assoc, e, Matrix.mul_assoc]⟩
  inv_mem' := fun {g} ⟨η, a, e⟩ => ⟨_, inv_mem a, by
    rw [← Matrix.mul_one (_ * φ), ← map_one μ', ← mul_inv_cancel g, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc φ, ← e, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]⟩
end

variable {T T' : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {m' : T'.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {y : T'.X} {f f' : T.R} {t : ℂˣ}
theorem ev_maps_into_valuation (h : m.triplet_structure V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure h.1) (m.mem_B_iff_mem_Galois_and_integral.1 a).2
theorem mem_BV_of_le {B : Subgroup T.G} (h : A ≤ B) (a : f ∈ m.B V B) : f ∈ m.B V A := m.mem_B_iff_mem_Galois_and_integral.2 ((m.mem_B_iff_mem_Galois_and_integral.1 a).imp_left fun b g k => b g (h k))
theorem ev_smul_eq_mul_valuation_integral_closure_galois (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.integer_matrix_one i t x).trans (by rw [pow_one])
theorem valuation_invariant_under_group_action_derivative_vanishing_finite_index (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (v : V.valuation t.1 = 1) (x : T.X) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) :=
  (congrArg _ (h t x)).trans (by rw [map_mul, map_pow, v, one_pow, one_mul])
theorem homogeneous_in_weights (h : m.triplet_structure V x) (v : V.valuation t.1 = 1) : m.triplet_structure V (t • x) := ⟨fun i => (V.valuation_le_one_iff _).1
  ((valuation_invariant_under_group_action_derivative_vanishing_finite_index (m.integer_matrix_one i) v x).trans_le ((V.valuation_le_one_iff _).2 (h.1 i))), h.2.imp fun c k => ⟨k.1, (valuation_invariant_under_group_action_derivative_vanishing_finite_index (m.degree_valuation_property c) v x).trans k.2⟩⟩
theorem support_function_set {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 (by rintro rfl; exact m.degree_eq_e.1.ne (by simpa using m.degree_eq_e.2 _ k))
theorem zeta_one_nonzero (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, k, n⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1; (support_function_set k).imp n
theorem unit_scaling_invariant (h : m.triplet_structure V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := support_function_set k
  refine ⟨i, ((V.valuation_le_one_iff _).2 (h.1 i)).antisymm (not_lt.1 fun l => u.not_lt ?_)⟩
  rw [main_structure_graded_algebra_evaluation_complex.monomial_two_var, ← Finsupp.mul_prod_erase c i _ r, map_mul, map_mul, map_pow, map_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le l (Finsupp.mem_support_iff.1 r))
    ((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure (K := ⊤) h.1 _ (m.aeval_monomial_in_V V _)))
theorem monotone_in_c_independent_family_triangular_decomposition_3 (h : m.triplet_structure V x) {s : ℂ} (k : ∀ i, s * T.ev x (m.z i) ∈ V) : V.valuation s ≤ 1 := by
  obtain ⟨i, u⟩ := unit_scaling_invariant h
  have := (V.valuation_le_one_iff _).2 (k i)
  rwa [map_mul, u, mul_one] at this
theorem normalize_unit_evaluation (h : m.triplet_structure V x) (k : m.triplet_structure V (t • x)) : V.valuation t.1 = 1 := (monotone_in_c_independent_family_triangular_decomposition_3 h fun i => ev_smul_eq_mul_valuation_integral_closure_galois t x i ▸ k.1 i).antisymm
  ((inv_le_one₀ (V.valuation.pos_iff.2 t.ne_zero)).1 (map_inv₀ V.valuation t.1 ▸ monotone_in_c_independent_family_triangular_decomposition_3 k fun i => by
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, inv_mul_cancel_left₀ t.ne_zero]; exact h.1 i))
theorem annihilator_is_zero (h : m.integrality_expansion V) (x : T.X) : ∃ t : ℂˣ, m.triplet_structure V (t • x) := by
  obtain ⟨i₀, n⟩ := zeta_one_nonzero m x
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q := (V.valuation.pos_iff.2 n).trans_le (l i₀ (Finset.mem_univ _))
  have q' := V.valuation.pos_iff.1 q
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, ev_smul_eq_mul_valuation_integral_closure_galois, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure a _ (b c).2)) zero_le
    (((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure (K := ⊤) a _ (m.aeval_monomial_in_V V _))).lt_of_ne fun z => k ⟨c, u, z⟩)
theorem proportional_entries_from (h : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) : T.ev x f ∈ algebraic_closure_Q_in_C := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ algebraic_closure_Q_in_C := m.infl_bound_via_A (S := algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ algebraic_closure_Q_in_C from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral algebraic_closure_Q_in_C (T.ev x f) := (m.all_elements_integral f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)
theorem prime_span_is_prime (u0 : upper_sub) (G : hypothesis_structure_nonzero_weights m V p) {I τ} (c : bounded_spectrum_degree m V x I τ) {γ : ℂ → T.X} (e : γ 0 = x)
    (h : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0 := by
  classical
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  obtain ⟨a, k, u⟩ := c.2.1
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0 -
    ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g), add_mul, Finset.sum_add_distrib]; ring) (fun f g => by
      show _ - _ = T.ev x f * (_ - _) + T.ev x g * (_ - _)
      simp only [map_mul, deriv_fun_mul (d f) (d g), ad_exponential_additive, c.2.2.1, e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (fun a => by
      show (_ - _ : ℂ) = 0
      simp only [AlgHom.commutes, deriv_const, show algebraMap algebraic_closure_Q_in_C (analytic_path_structure T ℂ) a = C (algebraMap algebraic_closure_Q_in_C ℂ a) from rfl, frobenius_map_C]; simp)
    (fun b => by
      show (_ - _ : ℂ) = 0
      simp [c.2.2.2, frobenius_map_C, coeff_X, Finsupp.single_left_inj]) f
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left fun t => by simp [pow_eq_zero_iff'.1 ((map_pow (T.ev x) _ N).symm.trans t)] at u)

variable (L : lifting_condition_integrality_embedding_bounded T T')
theorem eval_lam_scalar_eq {a} (e : t.1 = L.s a y) (f : T.R) : T'.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, b, rfl⟩ := T.to_onnf_abbrev f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(L.ev.2 a j _ (b j)).2, ← e]; exact (b j t _).symm
variable (sub : rank_preserving_integrality) (inj : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (b : ∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m'.B V ⊥)
  (q : ∀ y, m'.triplet_structure V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.triplet_structure V (t • L.l y)) (pair_relation_preserves_integrality : ∀ a i y I τ, bounded_spectrum_degree m' V y I τ → lifting_data_pade_approximation_main V (τ (L.lam a (m.z i))))
include sub inj G q pair_relation_preserves_integrality
theorem preserved_under_lam (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (h : ∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f)) (a) {I τ} (c : bounded_spectrum_degree m' V y I τ) : lifting_data_pade_approximation_main V (τ (L.lam a f)) := by
  obtain ⟨a₀, t, e, k⟩ := q y c.1
  obtain ⟨I₀, τ₀, c₀⟩ := (inj T m V p G _).1 k
  obtain ⟨u, u1, double_submodule_via_product⟩ := c₀.2.1
  have c0 : ∀ f, constantCoeff (τ (L.lam a₀ f)) = T.ev (t • L.l y) f := fun f => (c.2.2.1 _).trans (eval_lam_scalar_eq L e f)
  have s : lifting_data_pade_approximation_main V (τ (L.lam a₀ f)) := Eq.mpr (congrArg (lifting_data_pade_approximation_main V) (sub T m V p G u u1 _ I₀ τ₀ (fun z => by simp [z] at double_submodule_via_product) c₀.2.2 _ (τ.comp (L.lam a₀)) c0 f))
    (subst_preserves_integrality (fun b => (map_sub _ _ _).trans (sub_eq_zero.2 (c0 _))) (fun b => integral_iff_mem_range_map.2 (sub_mem (integral_iff_mem_range_map.1 (pair_relation_preserves_integrality _ _ _ _ _ c)) ⟨C ⟨_, k.1 _⟩, map_C _ _⟩))
      (h _ _ _ c₀))
  obtain ⟨i, r⟩ := unit_scaling_invariant k
  obtain ⟨F, solve_linear_system, zmod_two⟩ := automorphism_preserves_subring (pair_relation_preserves_integrality a₀ i _ _ _ c) (c0 _ ▸ r)
  have w : L.lam a f * L.lam a₀ (m.z i) ^ j = L.lam a₀ f * L.lam a (m.z i) ^ j := ev_eq_implies_f_eq_f fun y => by
    simp only [map_mul, map_pow, (L.ev.2 _ j f d).2, (L.ev.2 _ 1 _ (m.integer_matrix_one i)).2]; ring
  rw [← mul_one (τ _), ← one_pow (M := analytic_path_structure T' ℂ) j, ← zmod_two, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, w, map_mul, map_pow]
  exact integral_iff_mem_range_map.2 (mul_mem (mul_mem (integral_iff_mem_range_map.1 s) (pow_mem (integral_iff_mem_range_map.1 (pair_relation_preserves_integrality _ _ _ _ _ c)) j)) (pow_mem (integral_iff_mem_range_map.1 solve_linear_system) j))
include b
theorem multiplicative_map_preserves_nilpotent (conclusion_3 : auxiliary_conditions_statement) (G' : hypothesis_structure_nonzero_weights m' V p) {Δ₁ Δ' : Subgroup T'.G} (K : peirce_condition m V Δ) (one_point_to_k : m.triplet_structure V x) (K' : peirce_condition m' V Δ₁) (le : m'.Γ ≤ Δ₁)
    (one_point_to_pair_snd : m'.triplet_structure V y) (bounded_of_succ : is_clearable_by_scaling m' V Δ₁ y) (cp : m'.integrality_expansion V) (ry : m'.rational_point_def algebraic_closure_Q_in_C y) (fintype_index : (Δ' ⊓ Δ₁).relIndex Δ₁ ≠ 0)
    (eq : ∀ η' ∈ Δ', ∃ η ∈ Δ, ∀ t : ℂˣ, ∃ u : ℂˣ, L.l (t • η' • y) = u • η • x) (a : f ∈ m.B V ⊥) (a' : f' ∈ m.B V ⊥) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f)
    (d' : T.cyclic_vector_property_cartan_subalgebra_spectral j' f') (h : ∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f) ∧ lifting_data_pade_approximation_main V (τ f')) (adic_complete_add_hom_zero : divisibility_at_point V Δ x (f * f')) :
    (∀ a, nilpotent_triple_condition m' V (L.lam a f)) ∨ ∀ a, nilpotent_triple_condition m' V (L.lam a f') := by
  refine forall_or_right.1 fun i => forall_or_left.1 fun i' => ((conclusion_3 T' m' V p G').2 Δ₁ y K' le one_point_to_pair_snd bounded_of_succ).2 cp ry _ fintype_index _ (b i f a) _ (b i' f' a')
    (fun y I τ c _ => ⟨preserved_under_lam L sub inj G q pair_relation_preserves_integrality d (fun y I τ c => (h y I τ c).1) i c, preserved_under_lam L sub inj G q pair_relation_preserves_integrality d' (fun y I τ c => (h y I τ c).2) i' c⟩)
    fun η' k t v => ?_
  obtain ⟨η, k', e⟩ := eq η' k.1
  obtain ⟨u, e⟩ := e t
  have r := homogeneous_in_weights (((K' η' k.2).1.2 y).2 one_point_to_pair_snd) v
  generalize t • η' • y = y at e r
  obtain ⟨-, t, -, s⟩ := q y r
  have w : ∀ i j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T'.ev y (L.lam i f) = (L.s i y / t) ^ j * T.ev (t • L.l y) f := fun i j f d => by
    rw [(L.ev.2 i j f d).2, show T.ev (t • L.l y) f = _ from d t _, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ t.ne_zero]
  have w' : ∀ i j, V.valuation ((L.s i y / t) ^ j) ≤ 1 := fun i j => (map_pow _ _ _).trans_le (pow_le_one₀ zero_le (monotone_in_c_independent_family_triangular_decomposition_3 s fun k => by
    simpa only [w i 1 _ (m.integer_matrix_one k), pow_one] using ev_maps_into_valuation r (b i _ (m.integral_closure_top_le_B bot_le (m.z_in_A_V_K V k)))))
  rw [map_mul, w i j f d, w i' j' f' d', mul_mul_mul_comm, ← map_mul, map_mul, map_mul]
  rw [e, smul_smul] at s ⊢
  exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' (w' _ _) (w' _ _)) zero_le (adic_complete_add_hom_zero η k' _ (normalize_unit_evaluation (((K η k').1.2 x).2 one_point_to_k) s))

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
