import Proofs.galois_wronskian_integrality
import Proofs.approximation_homomorphism_valuation
import Proofs.homogeneous_poly_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x x' : T.X} {ι : Type} {H F : T.X → ℂ} {j : ℕ}

theorem spec [Fintype ι] (c : ι → ℂ) (g : ι → T.R) (h : ∀ x, ∑ i, c i * T.ev x (g i) = 0) (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) :
    ∑ i, Λ (c i) • g i = 0 := by
  let b := Module.Basis.ofVectorSpace algebraic_closure_Q_in_C T.R
  have li : LinearIndependent ℂ fun k x => T.ev x (b k) := LinearIndependent.comp (T.ind _ b.linearIndependent.linearIndepOn_id)
    (fun k => ⟨b k, k, rfl⟩) fun _ _ e => b.injective (congrArg Subtype.val e)
  let φ := (Finsupp.mapRange.linearMap (Algebra.linearMap algebraic_closure_Q_in_C ℂ)).comp b.repr.toLinearMap
  have e : ((Finsupp.linearCombination ℂ fun k x => T.ev x (b k)).restrictScalars algebraic_closure_Q_in_C).comp φ =
      LinearMap.pi fun x => (T.ev x).toLinearMap := b.ext fun k => by ext x; simp [φ]
  have z : ∑ i, c i • φ (g i) = 0 := linearIndependent_iff.1 li _ (by
    rw [map_sum]; ext x
    refine Eq.trans ?_ (h x)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i * · x) (LinearMap.congr_fun e (g i)))
  refine b.repr.injective (Finsupp.ext fun k => ?_)
  have := congrArg (fun F => Λ (F k)) z
  simp only [Finsupp.finset_sum_apply, map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, map_zero] at this ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [mul_comm, mul_comm (c i)]
  exact (Λ.map_smul _ _).symm
theorem invariant_function_in_span [Fintype ι] {c : ι → ℂ} {g : ι → T.R} (e : ∀ x, H x = ∑ i, c i * T.ev x (g i)) (h : ∀ a ∈ A, ∀ x, H (a • x) = H x)
    (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) : ∑ i, Λ (c i) • g i ∈ T.span_implies A := fun a k => by
  have := spec c (fun i => T.ρ a (g i) - g i) (fun x => by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, rho_ev_commute, ← e, h _ (inv_mem k), sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this
theorem generator_in_span_modular_pair_constructions {S : Set T.R} (h : H ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ S) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f a b using fun i => (g i).2
  exact ⟨l, c, f, a, fun x => by simp only [Finset.sum_apply, ← b, Pi.smul_apply, smul_eq_mul]⟩
def expressible_by_small_shifted_circuit (T : structure_equiv_lift) : Subalgebra ℂ (T.X → ℂ) := Algebra.adjoin ℂ (Set.range fun f x => T.ev x f)
theorem invariant_element_finite_decomposition (h : H ∈ expressible_by_small_shifted_circuit T) (i : ∀ a ∈ A, ∀ x, H (a • x) = H x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.span_implies A) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, -, e⟩ := generator_in_span_modular_pair_constructions (S := Set.univ) (Submodule.span_mono (fun _ q => Set.image_univ.ge ((Submonoid.closure_le (S :=
    MonoidHom.mrange (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))).2 (fun _ => id) q)) ((Algebra.adjoin_eq_span ℂ _).le h))
  refine generator_in_span_modular_pair_constructions (Submodule.span_mono ?_ (Set.mem_of_eq_of_mem (by ext x; simp [e]) (singletons_iInf (k := algebraic_closure_Q_in_C) Finset.univ c fun i x => T.ev x (g i))))
  rintro _ ⟨Λ, rfl⟩
  exact ⟨_, invariant_function_in_span e i Λ, by ext x; simp [Algebra.smul_def]⟩
theorem aeval_pointwise_evaluation {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def equiv_data_structure_approximation_exponent_transfer (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem lift_concat [Finite ι] {y : ι → T.R} {u : T.R} (h : equiv_data_structure_approximation_exponent_transfer y u F) {c} (k : c ∈ m.χ) :
    ∃ n, (fun x => T.ev x ((m.monomial_two_var c * u) ^ (n + 1)) * F x) ∈ expressible_by_small_shifted_circuit T := by
  let Y : Option (ι ⊕ m.κ) → T.R := fun o => o.elim u (Sum.elim y m.z)
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  have r : ∀ P, ε P ∈ expressible_by_small_shifted_circuit T := fun P => (Algebra.adjoin_mono (Set.range_comp_subset_range Y _))
    ((Algebra.adjoin_range_eq_range_aeval ℂ _).ge ⟨P, rfl⟩)
  let 𝔞 : Ideal (MvPolynomial (Option (ι ⊕ m.κ)) ℂ) := ⟨⟨⟨{Q | ε Q * F ∈ expressible_by_small_shifted_circuit T}, fun a b => by
    simpa only [Set.mem_setOf_eq, map_add, add_mul] using add_mem a b⟩, by simp⟩, fun P Q a => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] using mul_mem (r P) a⟩
  obtain ⟨n, e⟩ : (c.prod fun i j => X (some (.inr i)) ^ j) * X none ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨A, l, fx⟩ := m.congruence_subset Y
    obtain ⟨x, e⟩ := m.exists_shift_adjusting (aeval Y) (aeval ξ) l.op (fun s => (Algebra.adjoin_le (S := symplectic_structure A) (Set.range_subset_iff.2 fx))
      ((Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ (show _ ∈ expressible_by_small_shifted_circuit T by
        rw [show ε (map (algebraMap algebraic_closure_Q_in_C ℂ) s) = 0 from _root_.funext fun x => by
          rw [aeval_pointwise_evaluation, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul]; exact zero_mem _)))
      (fun i => X (some (.inr i))) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X none * rename (some ∘ .inl) Q) (show _ ∈ expressible_by_small_shifted_circuit T from
      Set.mem_of_eq_of_mem (Eq.symm ?_) (r (X none * rename (some ∘ .inl) P)))))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, aeval_pointwise_evaluation, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x u = 0
      · simp [Y, q]
      · exact (congrArg _ ((b x q).symm.trans (mul_comm _ _))).trans (mul_assoc _ _ _).symm
  refine ⟨n, Set.mem_of_eq_of_mem ?_ (show _ ∈ expressible_by_small_shifted_circuit T from 𝔞.pow_mem_of_pow_mem e n.le_succ)⟩
  ext x
  simp [ε, Y, main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod]
theorem lift_zmod_equidistribution_approximation [Fintype ι] (a ξ : ι → V) (u : V.valuation (∑ i, (a i).1 * ξ i) = 1) : ∃ l : ι → algebraic_closure_Q_in_C, (∀ i, (l i : ℂ) ∈ V) ∧
    V.valuation (∑ i, (l i).1 * ξ i) = 1 ∧ ∀ η : ι → V, (∀ i, (η i).1 ∈ algebraic_closure_Q_in_C) → V.valuation (∑ i, (l i).1 * η i) = 1 →
      V.valuation (∑ i, (a i).1 * η i) = 1 := by
  let r := IsLocalRing.residue V
  have matrix_right_inverse : ∀ a : V, V.valuation a = 1 ↔ r a ≠ 0 := fun a => ((IsLocalRing.residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)).symm
  have matrix_left_inverse : ∀ a ξ : ι → V, V.valuation (∑ i, (a i).1 * ξ i) = 1 ↔ ∑ i, r (a i) • r (ξ i) ≠ 0 := fun a ξ => by
    simpa using matrix_right_inverse (∑ i, a i * ξ i)
  let k : Subfield (IsLocalRing.ResidueField V) := ⟨(algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap V.subtype).map r, by
    rintro _ ⟨c, q, rfl⟩
    by_cases z : r c = 0
    · exact ⟨c, q, by rw [z, inv_zero]⟩
    have v := (matrix_right_inverse c).2 z
    exact ⟨⟨c.1⁻¹, inv_mem' V v.not_lt⟩, algebraic_closure_Q_in_C.inv_mem q, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
      ((congrArg r (Subtype.ext (inv_mul_cancel₀ fun e => by simp [e] at v))).trans (map_one r)))⟩⟩
  obtain ⟨Λ, n⟩ := nonzero_combination_witnessed_by_functional (k := k) ((matrix_left_inverse _ _).1 u)
  choose l q e using fun i => (Λ (r (a i))).2
  refine ⟨fun i => ⟨l i, q i⟩, fun i => (l i).2, (matrix_left_inverse l ξ).2 (by simp only [e]; exact n), fun η s t => (matrix_left_inverse _ _).2 fun z => (matrix_left_inverse l η).1 t ?_⟩
  have := congrArg (fun y => (Λ y).1) z
  simp only [map_sum, map_zero, AddSubmonoidClass.coe_finset_sum] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (r (a i)), e]
  exact (congrArg Subtype.val (Λ.map_smul ⟨r (η i), η i, s i, rfl⟩ _)).symm
theorem ev_coeff_decomposition [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : parabolic_automorphism_structure j H) (e : ∀ x, H x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    H x = ∑ i, a i * T.ev x ((T.indicator_nnreal_module_map_teichmuller (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (H x)) (∑ i, .C (a i) * (T.indicator_nnreal_module_map_teichmuller (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← graded_map_eval_spec, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def algebraic_element (V : ValuationSubring ℂ) : Subring (ℂ × ℂ) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  one_mem' := ⟨one_mem V, one_mem V, by simp⟩
  zero_mem' := ⟨zero_mem V, zero_mem V, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact V.valuation.map_add_lt a.2.2 b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, by rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact a.2.2⟩
  mul_mem' := fun {p q} a b => ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, by
    rw [Prod.fst_mul, Prod.snd_mul, show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact V.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.1)).trans_lt b.2.2))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 b.2.1)).trans_lt a.2.2))⟩
section
variable {a a' b b' : ℂ}
theorem unit_val_ne_zero (u : V.valuation a = 1) : a ≠ 0 := fun z => by simp [z] at u
theorem u_is_closed (u : V.valuation a = 1) : a ∈ V := (V.valuation_le_one_iff _).1 u.le
theorem product_valuation_one_factors (h : a ∈ V) (k : b ∈ V) (u : V.valuation (a * b) = 1) : V.valuation a = 1 ∧ V.valuation b = 1 :=
  (IsUnit.mul_iff.1 ((V.valuation_eq_one_iff (⟨a, h⟩ * ⟨b, k⟩)).2 u)).imp (V.valuation_eq_one_iff _).1 (V.valuation_eq_one_iff _).1
theorem diagonal_in_near_diagonal (h : a ∈ V) : (a, a) ∈ algebraic_element V := ⟨h, h, by simp⟩
theorem near_diagonal_valuation_transfer (h : (a, a') ∈ algebraic_element V) (u : V.valuation a = 1) : V.valuation a' = 1 :=
  (V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap _ _).trans_lt (h.2.2.trans_eq u.symm))).trans u
theorem near_diagonal_invertible (h : (a, a') ∈ algebraic_element V) (u : V.valuation a = 1) : (a⁻¹, a'⁻¹) ∈ algebraic_element V := ⟨inv_mem' V u.not_lt, inv_mem' V (near_diagonal_valuation_transfer h u).not_lt, by
  rw [inv_sub_inv (unit_val_ne_zero u) (unit_val_ne_zero (near_diagonal_valuation_transfer h u)), map_div₀, map_mul, u, near_diagonal_valuation_transfer h u, one_mul, div_one, Valuation.map_sub_swap]; exact h.2.2⟩
theorem near_diagonal_division (h : (a, a') ∈ algebraic_element V) (u : V.valuation a = 1) (k : (a * b, a' * b') ∈ algebraic_element V) : (b, b') ∈ algebraic_element V := by
  simpa [unit_val_ne_zero u, unit_val_ne_zero (near_diagonal_valuation_transfer h u)] using mul_mem (near_diagonal_invertible h u) k
end
theorem ev_homogeneous_scaling {f} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (s : ℂˣ) (x : T.X) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem hasDerivAt_product_scaled (R : Type) [CommRing R] (I : Fin j → ι) : (∏ l, X (I l) : MvPolynomial ι R).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun _ _ => isHomogeneous_X R _
def perm_cond_apply (x x' : T.X) : T.R →+* ℂ × ℂ := (T.ev x : T.R →+* ℂ).prod (T.ev x')
theorem ev_pair_in_near_diagonal (h : m.congruent_mod_n V A x x') {f} (k : f ∈ m.B V A) : (T.ev x f, T.ev x' f) ∈ algebraic_element V := ⟨ev_maps_into_valuation h.1.1 k, ev_maps_into_valuation h.2.1.1 k, h.2.2 f k⟩
theorem equivalence_from_evaluation_pairwise (a : m.triplet_structure V x) (b : m.triplet_structure V x') (h : ∀ j, ∀ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (T.ev x f, T.ev x' f) ∈ algebraic_element V) : m.congruent_mod_n V A x x' :=
  ⟨a, b, fun f k => (show f ∈ (algebraic_element V).comap (perm_cond_apply x x') by
    rw [← graded_map_eval_one f, Polynomial.eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (h j _ (coeff_in_bounded_ideal k j) (graded_map_coeff_is_graded f j)) (pow_mem (one_mem _) _)).2.2⟩
theorem equivalence_scalar_invariance (h : m.congruent_mod_n V A x x') {t t' : ℂˣ} (c : (t.1, t'.1) ∈ algebraic_element V) (u : V.valuation t.1 = 1) : m.congruent_mod_n V A (t • x) (t' • x') :=
  equivalence_from_evaluation_pairwise (h.1.lift_mul_invariance u) (h.2.1.lift_mul_invariance (near_diagonal_valuation_transfer c u)) fun j f k d => by
    rw [ev_homogeneous_scaling d, ev_homogeneous_scaling d]; exact mul_mem (pow_mem c j) (ev_pair_in_near_diagonal h k)
theorem rel_divisor_down {B : Subgroup T.G} (l : B ≤ A) (h : m.congruent_mod_n V B x x') : m.congruent_mod_n V A x x' :=
  ⟨h.1, h.2.1, fun f k => h.2.2 f (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g a => (m.mem_B_iff_mem_Galois_and_integral.1 k).1 g (l a), (m.mem_B_iff_mem_Galois_and_integral.1 k).2⟩)⟩
theorem exists_unit_valuation_basis_element (a : m.triplet_structure V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, u⟩ := (membership_char_equivalence.1 a).2; (support_function_set k).imp u
theorem evaluation_group_action_invariant_valuation_subgroup_factorization {f} (h : f ∈ T.span_implies A) {g} (a : g ∈ A) (x : T.X) : T.ev (g • x) f = T.ev x f := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x, h g a]
theorem vanishing_sum [Fintype ι] (c : ι → algebraic_closure_Q_in_C) {g : ι → T.R} (h : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (g i)) : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i, c i • g i) := fun s x => by
  simp only [map_sum, map_smul, fun i => h i s x, Finset.mul_sum, mul_smul_comm]
structure OpSubgroupStructure (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ) (A : Subgroup T.G) : Prop where
  h_mu_property : derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m V p
  op : A ∈ T.Op
  le : A ≤ m.Γ
  etale_and_subring : m.frame_structure_pade_approximation_main V A
structure bracket_structure (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (A : Subgroup T.G) (u : T.R) (F : T.X → ℂ) : Prop where
  mem : u ∈ m.A V ⊤ ∧ ∃ w, T.cyclic_vector_property_cartan_subalgebra_spectral w u
  lq : ∃ (ι : Type) (_ : Finite ι) (y : ι → T.R), equiv_data_structure_approximation_exponent_transfer y u F
  hm : parabolic_automorphism_structure 0 F
  inv : ∀ g ∈ A, ∀ x, T.ev x u ≠ 0 → F (g • x) = F x
  extract_witness_from_existential_bounded_field_degree_framework : ∀ x, m.triplet_structure V x → V.valuation (T.ev x u) = 1 → F x ∈ V
variable {p : ℕ} {u : T.R} (valuation_integral_condition_unconditional : valuation_integral_condition) (l : OpSubgroupStructure m V p A) (h : bracket_structure m V A u F) (a : m.triplet_structure V x) (b : V.valuation (T.ev x u) = 1)
include valuation_integral_condition_unconditional l h a b
theorem mem_open_map_mul : ∃ s ∈ m.A V ⊤, V.valuation (T.ev x s) = 1 ∧ ∃ (i j r : ℕ) (c : Fin r → V) (f : Fin r → m.B V A), T.cyclic_vector_property_cartan_subalgebra_spectral i s ∧
    (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (f i)) ∧ ∀ x, T.ev x s * F x = ∑ i, (c i).1 * T.ev x (f i) := by
  obtain ⟨c, k, v⟩ := a.2
  obtain ⟨ι, _, y, q⟩ := h.lq
  obtain ⟨n, e⟩ := lift_concat q k
  obtain ⟨w, d⟩ := h.mem.2
  have s := pow_mem (mul_mem (m.aeval_monomial_in_V V c) h.mem.1) (n + 1)
  obtain ⟨r, c', f, fx, e⟩ := invariant_element_finite_decomposition (A := A) e fun g t x => by
    rw [evaluation_group_action_invariant_valuation_subgroup_factorization (m.integral_closure_K_mem_Galois s) (l.le t)]
    by_cases z : T.ev x u = 0
    · simp [z]
    · rw [h.inv g t x z]
  obtain ⟨N, r, c', f, e'⟩ := valuation_integral_condition_unconditional T m V p l.h_mu_property A l.op l.le l.etale_and_subring u h.mem.1 ⟨x, a, b⟩ r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.ev_preserves_valuation_on_integral_closure i.1 _ s) (h.extract_witness_from_existential_bounded_field_degree_framework x i z)) c k
  have d' := mul_reverses_order (trace_power_mul_index (m.degree_valuation_property c) N) (trace_power_mul_index (mul_reverses_order (m.degree_valuation_property c) d) (n + 1))
  exact ⟨_, mul_mem (pow_mem (m.aeval_monomial_in_V V c) N) s, by simp [v, b], _, _, r, c', fun i => ⟨_, coeff_in_bounded_ideal (f i).2 _⟩, d', fun i => graded_map_coeff_is_graded _ _,
    ev_coeff_decomposition (H := fun x => T.ev x _ * F x) (fun t x => by simp only [ev_homogeneous_scaling d', h.hm t x, pow_zero, one_mul]; exact mul_assoc _ _ _) fun x => by
      rw [← e', ← e, map_mul, map_pow, mul_assoc]⟩
theorem equivalence_implies_F_pair_in_relation (k : m.congruent_mod_n V A x x') : (F x, F x') ∈ algebraic_element V := by
  obtain ⟨s, q, v, -, -, r, c, f, -, -, e⟩ := mem_open_map_mul valuation_integral_condition_unconditional l h a b
  refine near_diagonal_division (ev_pair_in_near_diagonal k (m.integral_closure_top_le_B l.le q)) v ?_
  rw [e, e, prod_mk_sum]
  exact sum_mem fun i _ => mul_mem (diagonal_in_near_diagonal (c i).2) (ev_pair_in_near_diagonal k (f i).2)
theorem unit_valuation_F_implies_basis_existence (k : V.valuation (F x) = 1) : ∃ j, ∃ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ V.valuation (T.ev x f) = 1 ∧ ∀ x', m.triplet_structure V x' →
    m.rational_point_def algebraic_closure_Q_in_C x' → V.valuation (T.ev x' f) = 1 → V.valuation (T.ev x' u) = 1 ∧ V.valuation (F x') = 1 := by
  obtain ⟨s, q, v, i, j, r, c, f, -, d', e⟩ := mem_open_map_mul valuation_integral_condition_unconditional l h a b
  obtain ⟨w, d⟩ := h.mem.2
  obtain ⟨c', i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := lift_zmod_equidistribution_approximation c (fun i => ⟨_, ev_maps_into_valuation a.1 (f i).2⟩) (by rw [← e, map_mul, v, k, one_mul])
  have t : ∑ i, c' i • (f i).1 ∈ m.B V A := sum_mem fun i _ => Algebra.smul_def (c' i) (f i).1 ▸ mul_mem (m.integral_closure_top_le_B l.le (m.coeq_mem_span (i_two_ge_one i))) (f i).2
  have ev : ∀ x, T.ev x (∑ i, c' i • (f i).1) = ∑ i, (c' i).1 * T.ev x (f i) := fun x => by simp [Algebra.smul_def]
  refine ⟨_, _, mul_mem (m.integral_closure_top_le_B l.le h.mem.1) t, mul_reverses_order d (vanishing_sum c' d'), by rw [map_mul, map_mul, b, ev, inv_gamma_mul_eq_one, one_mul], fun x' a' r' v' => ?_⟩
  obtain ⟨v1, v2⟩ := product_valuation_one_factors (m.ev_preserves_valuation_on_integral_closure a'.1 _ h.mem.1) (ev_maps_into_valuation a'.1 t) ((congrArg _ (map_mul _ _ _)).symm.trans v')
  exact ⟨v1, (product_valuation_one_factors (m.ev_preserves_valuation_on_integral_closure a'.1 _ q) (h.extract_witness_from_existential_bounded_field_degree_framework x' a' v1) ((congrArg _ (e x')).trans (iterate_three_eq_compose (fun i => ⟨_, ev_maps_into_valuation a'.1 (f i).2⟩)
    (fun i => mem_algebraicClosure_iff.2 (ev_is_algebraic_dense_approximation_module_transfer r' _)) (ev x' ▸ v2)))).2⟩

end almost_complex_lattice_automorphic.galois_analytic_division_framework.B
