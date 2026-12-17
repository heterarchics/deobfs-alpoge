import Proofs.prime_pullback_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main.ultraproduct_germs_and_hyperfilter
open MvPolynomial Filter E291425
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev eigenvalue_symmetry_condition : Filter ℕ := hyperfilter ℕ
abbrev germ_of_type (L : Type) : Type := Germ eigenvalue_symmetry_condition L
def π : (ℕ → L) →+* germ_of_type L := Germ.coeRingHom eigenvalue_symmetry_condition
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem pi_eq_iff_eventually_eq {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in eigenvalue_symmetry_condition, a n = b n := Germ.coe_eq
theorem pi_eq_zero_iff_eventually_zero {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in eigenvalue_symmetry_condition, a n = 0 := by rw [← map_zero π, pi_eq_iff_eventually_eq]; rfl
theorem pi_ne_zero_iff_eventually_ne_zero {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in eigenvalue_symmetry_condition, a n ≠ 0 := pi_eq_zero_iff_eventually_zero.not.trans Ultrafilter.eventually_not.symm
theorem limit_zero_iff_pi_zero (a : ℕ → L) : ∀ᶠ n in eigenvalue_symmetry_condition, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (pi_eq_zero_iff_eventually_zero.1 h).mono fun _ e => iff_of_true e h
  · exact (pi_ne_zero_iff_eventually_ne_zero.1 h).mono fun _ e => iff_of_false e h
theorem pi_surjective : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem ultrafilter_lift_surjective (z : τ → germ_of_type L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => pi_surjective (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem reindex_preserves_property_constructible_predicate_algebraic_geometry [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in eigenvalue_symmetry_condition, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, pi_eq_zero_iff_eventually_zero, eventually_all]
theorem eventually_forall {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in eigenvalue_symmetry_condition, Φ n (x n)) : ∀ᶠ n in eigenvalue_symmetry_condition, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem ev_const {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in eigenvalue_symmetry_condition, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in eigenvalue_symmetry_condition, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem implies_alg_closed [IsAlgClosed L] : IsAlgClosed (germ_of_type L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective pi_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def structure_good_function (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (germ_of_type L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in eigenvalue_symmetry_condition, map (ev L n) P = A n
theorem bounded_seq_has_limit [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in eigenvalue_symmetry_condition, (A n).totalDegree ≤ b) : ∃ B, structure_good_function A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem germ_polynomial_expansion (B : MvPolynomial τ (germ_of_type L)) : ∃ A, structure_good_function A B := by
  obtain ⟨P, rfl⟩ := map_surjective π pi_surjective B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem isUnit_iff_nonvanishing {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace structure_good_function
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (germ_of_type L)}
theorem congr (h : structure_good_function A B) (e : ∀ᶠ n in eigenvalue_symmetry_condition, A n = A' n) : structure_good_function A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : structure_good_function A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, pi_eq_iff_eventually_eq]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem singular_locus (h : structure_good_function A B) : ∀ᶠ n in eigenvalue_symmetry_condition, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => limit_zero_iff_pi_zero (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : structure_good_function A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in eigenvalue_symmetry_condition, p (A n).support :=
  ⟨fun a => h.singular_locus.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.singular_locus).exists; v ▸ u⟩
theorem zero_2 (h : structure_good_function A B) : B = 0 ↔ ∀ᶠ n in eigenvalue_symmetry_condition, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem one_point_to_flag (h : structure_good_function A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in eigenvalue_symmetry_condition, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : structure_good_function A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in eigenvalue_symmetry_condition, (A n).IsHomogeneous e := h.one_point_to_flag 1 e
theorem degree_2 (h : structure_good_function A B) : ∀ᶠ n in eigenvalue_symmetry_condition, (A n).totalDegree = B.totalDegree :=
  h.singular_locus.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem mem_and_inv_mem_implies_reduction_nonzero (h : structure_good_function A B) : IsUnit B ↔ ∀ᶠ n in eigenvalue_symmetry_condition, IsUnit (A n) := by
  simpa only [isUnit_iff_nonvanishing, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : structure_good_function A B) (h' : structure_good_function A' B') : structure_good_function (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem sub_2 (h : structure_good_function A B) (h' : structure_good_function A' B') : structure_good_function (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : structure_good_function A B) (h' : structure_good_function A' B') : B = B' ↔ ∀ᶠ n in eigenvalue_symmetry_condition, A n = A' n := by
  simpa only [sub_eq_zero] using (h.sub_2 h').zero_2
theorem C (c : ℕ → L) : structure_good_function (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : structure_good_function (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem G_bind [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (germ_of_type L)} (hg : ∀ i, structure_good_function (fun n => g n i) (g' i))
    (h : structure_good_function A B) : structure_good_function (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q field_extension_valuation_closure existence_of_t_and_pi using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext field_extension_valuation_closure], (e.and (eventually_all.2 existence_of_t_and_pi)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : structure_good_function A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, pi_eq_iff_eventually_eq]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem dvd_eventually (h : structure_good_function A B) (h' : structure_good_function A' B') (d : B ∣ B') : ∀ᶠ n in eigenvalue_symmetry_condition, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := germ_polynomial_expansion c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem height_one_ideal [Finite τ] (h : structure_good_function A B) (p : ∀ᶠ n in eigenvalue_symmetry_condition, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.mem_and_inv_mem_implies_reduction_nonzero.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := germ_polynomial_expansion a
    obtain ⟨b', hb⟩ := germ_polynomial_expansion b
    rw [ha.mem_and_inv_mem_implies_reduction_nonzero, hb.mem_and_inv_mem_implies_reduction_nonzero, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end structure_good_function
theorem injective_eval_iff_eventually [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (germ_of_type L)}
    (hg : ∀ i, structure_good_function (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in eigenvalue_symmetry_condition, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in eigenvalue_symmetry_condition, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, pi_eq_zero_iff_eventually_zero, eventually_all]
  refine ⟨fun h => eventually_forall fun y => Ultrafilter.eventually_imp.2 fun a => reindex_preserves_property_constructible_predicate_algebraic_geometry.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := ultrafilter_lift_surjective t
  exact reindex_preserves_property_constructible_predicate_algebraic_geometry.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem rep_coeff_eq_eval_coeff {m : ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure L 1} {q : ℕ → hermitian_complex_structure L 2} (h : ∀ᶠ n in eigenvalue_symmetry_condition, homogeneous_prime_annihilator m (ι n) (q n)) :
    ∃ ι' q', homogeneous_prime_annihilator m ι' q' ∧ (∀ i, structure_good_function (fun n => ι n i) (ι' i)) ∧ structure_good_function q q' := by
  choose ι' a using fun i => bounded_seq_has_limit (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := bounded_seq_has_limit (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (injective_eval_iff_eventually a).2 (h.mono fun n e => e.nz), b.height_one_ideal (h.mono fun n e => e.prime),
    (structure_good_function.G_bind a b).zero_2.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem finite_divisors_of_nonzero {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem bind_preserves_weighted_homogeneity {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem eval_bind_one_eq_ev_compose {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end height_chain_conjectures.approximation_germ_main.ultraproduct_germs_and_hyperfilter
