import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.tensor_map_injectivity_eventually
open valuation_derivation_degree.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem constant_predicate_is_directed (p : Prop) : finitely_generated_subring_property fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem membership_predicate_is_directed (a : K) : finitely_generated_subring_property fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem directed_predicate_congruence (h : finitely_generated_subring_property P) (e : ∀ R, P' R ↔ P R) : finitely_generated_subring_property P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem directed_predicate_conjunction (h : finitely_generated_subring_property P) (h' : finitely_generated_subring_property P') : finitely_generated_subring_property fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem eventually_exists_of_eventually {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, finitely_generated_subring_property (P i)) : finitely_generated_subring_property fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem eventually_imp_of_eventually {p : Prop} (h : p → finitely_generated_subring_property P) : finitely_generated_subring_property fun R => p → P R := by
  by_cases e : p
  · exact directed_predicate_congruence (h e) (by simp [e])
  · exact directed_predicate_congruence (constant_predicate_is_directed True) (by simp [e])

theorem eventually_finset_forall {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, finitely_generated_subring_property (P i)) :
    finitely_generated_subring_property fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact directed_predicate_congruence (constant_predicate_is_directed True) (by simp)
  | insert i T _ ih => exact directed_predicate_congruence (directed_predicate_conjunction (h i) ih) (by simp)

theorem eventually_forall_of_finset {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, finitely_generated_subring_property (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : finitely_generated_subring_property fun R => ∀ i, P i R :=
  directed_predicate_congruence (eventually_finset_forall T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem eventually_fintype_forall {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, finitely_generated_subring_property (P i)) :
    finitely_generated_subring_property fun R => ∀ i, P i R := eventually_forall_of_finset Finset.univ h (by simp)

theorem eventually_mem_span_generated (s : Set L) (y : L) : finitely_generated_subring_property fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => algebra_map_mem_gen (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => mem_gen_of_mem_set hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem integral_iff (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem eventually_mem_adjoin (φ y : L) : finitely_generated_subring_property fun R : Subring K => y ∈ integral_closure_gen_valuation_ring_axioms R φ :=
  directed_predicate_congruence (eventually_exists_of_eventually fun p : L[X] => directed_predicate_conjunction (constant_predicate_is_directed _) (eventually_forall_of_finset p.support (fun i => eventually_mem_span_generated {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => mem_adjoin_iff_isIntegral_valuation_ring_axioms.trans (integral_iff _ _)

theorem eventually_integral_over_generated (s : Set L) (y : L) : finitely_generated_subring_property fun R : Subring K => is_unit_in_subring_valuation_ring_axioms (gen R s) y :=
  directed_predicate_conjunction (constant_predicate_is_directed _) (directed_predicate_conjunction (eventually_mem_span_generated _ _) (eventually_mem_span_generated _ _))

theorem eventually_integral_over_subring (y : K) : finitely_generated_subring_property fun R : Subring K => is_unit_in_subring_valuation_ring_axioms R y :=
  directed_predicate_conjunction (constant_predicate_is_directed _) (directed_predicate_conjunction (membership_predicate_is_directed _) (membership_predicate_is_directed _))

theorem eventually_coefficients_in_subring (p : K[X][Y]) : finitely_generated_subring_property fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  eventually_forall_of_finset p.support (fun i => eventually_forall_of_finset (p.coeff i).support (fun _ => membership_predicate_is_directed _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem eventually_finite_generation {n : ℕ} (e : Fin n → L) (y : L) : finitely_generated_subring_property fun R : Subring K => span_over_subring R e y :=
  eventually_exists_of_eventually fun _ => directed_predicate_conjunction (eventually_fintype_forall fun _ => membership_predicate_is_directed _) (constant_predicate_is_directed _)

theorem eventually_transfer (h : finitely_generated_subring_property P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : finitely_generated_subring_property P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → place_type_measure_minkowski_constructions K L)

theorem eventually_differential_condition (c : reduction_problem_data K L m) : finitely_generated_subring_property fun R : Subring K => c.good_function_structure_probabilistic_independence_bounds R Q := by
  have h1 : finitely_generated_subring_property fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    directed_predicate_congruence (directed_predicate_conjunction (eventually_coefficients_in_subring c.G) (eventually_coefficients_in_subring c.h)) (by simp [forall_and])
  have h2 : finitely_generated_subring_property fun R : Subring K =>
      ∃ p ∈ ({derivative_monomial_map c.G, derivative c.G, h_and_x4_coprime c.G} : Set K[X][Y]), is_unit_in_subring_valuation_ring_axioms (c.ring R) (c.val p) :=
    eventually_exists_of_eventually fun _ => directed_predicate_conjunction (constant_predicate_is_directed _) (eventually_integral_over_generated _ _)
  have h3 : finitely_generated_subring_property fun R : Subring K => ∀ j, c.log_val_sum_bound = some j → is_unit_in_subring_valuation_ring_axioms (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.denominator_2 Q ∈ c.ring R :=
    eventually_fintype_forall fun j => eventually_imp_of_eventually fun _ => directed_predicate_conjunction (eventually_integral_over_generated _ _) (directed_predicate_conjunction (eventually_forall_of_finset {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => eventually_imp_of_eventually fun _ => directed_predicate_conjunction (constant_predicate_is_directed _) (membership_predicate_is_directed _)) fun y hy _ h => absurd (by simpa using h) hy)
      (eventually_mem_span_generated _ _))
  exact eventually_transfer (directed_predicate_conjunction h1 (directed_predicate_conjunction h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem eventually_derivation_iterate (d : Derivation K L L) (k : ℕ) (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) :
    finitely_generated_subring_property fun R : Subring K => Δ.good_function_structure_probabilistic_independence_bounds R Q d k := by
  have h1 : finitely_generated_subring_property fun R : Subring K => ∀ b, span_over_subring R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    eventually_fintype_forall fun _ => directed_predicate_conjunction (eventually_finite_generation _ _) (eventually_mem_span_generated _ _)
  have h2 : finitely_generated_subring_property fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ integral_closure_gen_valuation_ring_axioms R (Δ.φ b) :=
    eventually_fintype_forall fun _ => eventually_fintype_forall fun _ => eventually_mem_adjoin _ _
  have h3 : finitely_generated_subring_property fun R : Subring K => ∀ b, ∀ c ∈ Δ.torsor_construction b, c.φ = Δ.φ b ∧ c.good_function_structure_probabilistic_independence_bounds R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ is_unit_in_subring_valuation_ring_axioms (c.ring R) (Δ.u b / c.log_of_bounded Q d ^ k) :=
    eventually_fintype_forall fun _ => eventually_finset_forall _ fun c => directed_predicate_conjunction (constant_predicate_is_directed _) (directed_predicate_conjunction (eventually_differential_condition Q c) (directed_predicate_conjunction (eventually_mem_span_generated _ _)
      (directed_predicate_conjunction (eventually_fintype_forall fun _ => eventually_mem_span_generated _ _) (eventually_integral_over_generated _ _))))
  have h4 : finitely_generated_subring_property fun R : Subring K => ∀ b, ∃ β : reduction_problem_data K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.torsor_construction b, β c * c.val c.h = 1 := by
    refine eventually_fintype_forall fun b => directed_predicate_congruence (eventually_exists_of_eventually fun β : reduction_problem_data K L m → L => directed_predicate_conjunction (eventually_finset_forall (Δ.torsor_construction b)
      fun c => eventually_mem_span_generated (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (constant_predicate_is_directed (∑ c ∈ Δ.torsor_construction b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.torsor_construction b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine eventually_transfer (directed_predicate_conjunction h1 (directed_predicate_conjunction h2 (directed_predicate_conjunction h3 (directed_predicate_conjunction h4 (directed_predicate_conjunction ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.local_deriv_bound, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact eventually_fintype_forall fun _ => eventually_exists_of_eventually fun _ => eventually_exists_of_eventually fun _ => eventually_exists_of_eventually fun _ =>
      directed_predicate_conjunction (eventually_fintype_forall fun _ => eventually_mem_span_generated _ _) (directed_predicate_conjunction (constant_predicate_is_directed _) (eventually_integral_over_subring _))
  · exact eventually_exists_of_eventually fun _ => eventually_exists_of_eventually fun _ => eventually_exists_of_eventually fun _ =>
      directed_predicate_conjunction (eventually_fintype_forall fun _ => eventually_mem_span_generated _ _) (directed_predicate_conjunction (constant_predicate_is_directed _) (eventually_integral_over_subring _))

end bounded_height_framework.filter_structure_shift_lift_convexity.tensor_map_injectivity_eventually
