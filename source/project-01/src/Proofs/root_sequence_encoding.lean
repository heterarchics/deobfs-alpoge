import Proofs.computable_choice_limit
import Proofs.padic_algcl_computability

namespace number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure

open prime_ideal_containment_set Filter Polynomial

theorem finite_set_bijection_nat : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def poly_roots_set (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def root_sequence_encoding (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ poly_roots_set g n

def index_reindexing_map (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def phi_representable (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (index_reindexing_map d (q 0)) * v (index_reindexing_map d (q 1)) + v (index_reindexing_map d (q 2)) = v (index_reindexing_map d (q 3))

variable {g d}

theorem root_sequence_encoding.congr {n : ℕ} {v w : ℕ → Ω} (h : root_sequence_encoding g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : root_sequence_encoding g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem root_sequence_encoding.mem_2 {k : ℕ} {v : ℕ → Ω} (h : root_sequence_encoding g d k.unpair.1 v) :
    v (index_reindexing_map d k) ∈ poly_roots_set g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem truncated_pair_identity {n i : ℕ} (h : i < d n + 1) : index_reindexing_map d (Nat.pair n i) = Nat.pair n i := by
  rw [index_reindexing_map, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem existence_bounded_coupling (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, root_sequence_encoding g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ poly_roots_set g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem exists_stable_limit_root_sequence (x : ℕ → {v : ℕ → Ω // ∀ n, root_sequence_encoding g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, root_sequence_encoding g d n v}, ∀ q, ∃ᶠ n in atTop, (phi_representable d q (x n).1 ↔ phi_representable d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (index_reindexing_map d k) = c := by
    intro k
    have hf : (poly_roots_set g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (index_reindexing_map d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).mem_2, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (index_reindexing_map d k) = y (index_reindexing_map d k) := fun k => by
    have := hy (index_reindexing_map d k)
    rwa [show index_reindexing_map d (index_reindexing_map d k) = index_reindexing_map d k from truncated_pair_identity (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, truncated_pair_identity hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [phi_representable, hm]

end

theorem root_encoding_is_primcodable {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    arith_formula_definable fun n _ _ v => root_sequence_encoding g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun n i => (g n).coeff i = 0) (computable_pred_eq_computable_function_closure_5 h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((computably_representable.G_base_variable (A := ℕ × ℕ) (const 0)).eq (computably_representable.G_base_variable (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).exists_nat_bounded (n := fun n => d n + 1) (by fun_prop)
  have a2 := (computably_representable.finsum_x ((computably_representable.int h2).mul ((computably_representable.G_base_variable (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq computably_representable.zero_2
  refine ((a1.iff (((computably_representable.G_base_variable (const 0)).eq computably_representable.zero_2).or_2 ((arith_formula_definable.const a0).holds_for_and a2))).forall_list_of_length
    (const 1)).primcodable_congr_number_field_discriminant_height_bounds fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [root_sequence_encoding, poly_roots_set, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [list_append_stream_beyond_length (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [list_append_stream_beyond_length hw] using h (primrec_fst_of_tuple w v 0)

theorem primcodable_implies_main_result (h : prime_witness_computable_pred) : ∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, computable_ring := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := finite_set_bijection_nat
  have hix : Computable (index_reindexing_map d) := by unfold index_reindexing_map; fun_prop
  have ratio_le_sum_cross : ∀ j, computably_representable fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (index_reindexing_map d (x.2.1 j)) := fun j => computably_representable.G_base_variable (by fun_prop)
  have hb : ∀ j, arith_formula_definable fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      root_sequence_encoding g d (x.2.1 j).unpair.1 v := fun j => (root_encoding_is_primcodable h1 h2 hd).index (by fun_prop)
  have h3 := computable_pred_exists_witness h (((arith_formula_definable.computable_forall_finite hb).holds_for_and (((((ratio_le_sum_cross 0).mul (ratio_le_sum_cross 1)).add (ratio_le_sum_cross 2)).eq (ratio_le_sum_cross 3)).iff
    (arith_formula_definable.const (computable_pred_eq_computable_function_closure_5 (snd Computable.snd) (const true))))).computable_forall_list id')
  obtain ⟨x, hx⟩ := limit_computable_choice (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, root_sequence_encoding g d n v}) (fun p _ q v => phi_representable d q v.1)
    (fun p _ => nonempty_subtype.2 (existence_bounded_coupling hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, ratio_le_sum_cross⟩ => by
      obtain ⟨u, hu⟩ := existence_bounded_coupling (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if root_sequence_encoding g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : root_sequence_encoding g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have nat_index_eq : ∀ j, root_sequence_encoding g d (index_reindexing_map d (q.1 j)).unpair.1 v := fun j => by
          rw [index_reindexing_map, Nat.unpair_pair]; exact (ratio_le_sum_cross q hq).1 j
        simp only [phi_representable, nat_index_eq, if_true]
        exact (ratio_le_sum_cross q hq).2,
      fun ⟨v, ratio_le_sum_cross⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, ratio_le_sum_cross q hq⟩⟩⟩)
    fun p _ => exists_stable_limit_root_sequence
  obtain ⟨v, ratio_le_sum_cross, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, root_sequence_encoding g d n v) ∧
      ComputablePred fun q => phi_representable d q v :=
    ⟨_, (x 2 inferInstance).2, (computable_pred_comp_computable_function_closure_5 hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic)).map (pair_shift 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, pair_shift 2 z = v (index_reindexing_map d k) := by
    intro k
    rcases (ratio_le_sum_cross k.unpair.1).mem_2 with h5 | ⟨h5, reduction_coordinate_height_dichotomy⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at reduction_coordinate_height_dichotomy
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic).injective_int).2 h5) reduction_coordinate_height_dichotomy
  choose ν hν using this
  refine diophantine_equation_undecidable (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, g_at_base, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic) (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (ratio_le_sum_cross n (pair_shift 2 z)).2 (Or.inr ⟨g_at_base, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (pair_shift 2).injective (by rw [hν, truncated_pair_identity hi, h5])⟩
  · simp only [phi_representable, ← hν, ← map_mul, ← map_add, (pair_shift 2).injective.eq_iff]

end number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure

namespace number_field_discriminant_height_bounds

theorem primcodable_implies_main_result (h : prime_witness_computable_pred) : ∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, prime_ideal_containment_set.computable_ring :=
  computable_enumeration_algebraic_closure.primcodable_implies_main_result h

end number_field_discriminant_height_bounds
