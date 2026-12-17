import Proofs.injective_encoding_instances
set_option autoImplicit false

noncomputable section
open arithmetical_definability.construction_data_bounded_families_cusp_forms MvPolynomial
namespace ideal_saturation_main_theorems.E.primitive_recursive_encoding_bounds
open Nat.Partrec.Code in
theorem fold_list {E : ℕ → ℕ → ℕ} (h : Computable₂ E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ σ k, (∀ n, R n (σ.pair k) ≠ 0 → R n (σ.pair k) - 1 = E σ k) ∧ ∃ n, R n (σ.pair k) ≠ 0 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec)
  have m : ∀ x σ k, x ∈ c.eval (σ.pair k) ↔ x = E σ k := fun x σ k => by
    rw [e]
    exact Part.mem_some_iff.trans (by simp only [Nat.unpair_pair])
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun σ k => ⟨fun n z => ?_, ?_⟩⟩
  · rcases (evaln n c (σ.pair k)).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [absurd (congrArg Encodable.encode q) z, (congrArg (Encodable.encode · - 1) q).trans ((m x σ k).1 (evaln_sound q))]
  · obtain ⟨n, q⟩ := evaln_complete.1 ((m _ σ k).2 rfl)
    exact ⟨n, (congrArg Encodable.encode (q : evaln n c (σ.pair k) = some (E σ k))).trans_ne (Nat.succ_ne_zero _)⟩
def weight_function_sieve_bilinear_intersection_axioms : ℕ → ℕ → ℕ
  | 0, c => c.unpair.1
  | i + 1, c => weight_function_sieve_bilinear_intersection_axioms i c.unpair.2
theorem primrec_fst_unpair : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrec_snd_unpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrec_iterate_unpair_snd : ∀ i, Primrec (weight_function_sieve_bilinear_intersection_axioms i)
  | 0 => primrec_fst_unpair
  | i + 1 => (primrec_iterate_unpair_snd i).comp primrec_snd_unpair
theorem arith_term_encode (n : ℕ) : ∃ B, Primrec B ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ c ≤ B σ, ∀ i < n, weight_function_sieve_bilinear_intersection_axioms i c = v i := by
  induction n with
  | zero => exact ⟨_, .const 0, fun _ _ _ => ⟨0, le_rfl, fun i l => absurd l i.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨B, p, h⟩ := ih
    have q : Primrec fun σ => σ + B σ + 1 := Primrec.succ.comp (Primrec.nat_add.comp .id p)
    refine ⟨_, Primrec.nat_mul.comp q q, fun σ v l => ?_⟩
    obtain ⟨c, a, b⟩ := h σ (fun i => v (i + 1)) fun i => l _
    have : max (v 0) c + 1 ≤ σ + B σ + 1 := by have := l 0; omega
    refine ⟨(v 0).pair c, (Nat.pair_lt_max_add_one_sq _ _).le.trans ((sq _).trans_le (Nat.mul_le_mul this this)), ?_⟩
    rintro (_ | i) l
    · rw [weight_function_sieve_bilinear_intersection_axioms, Nat.unpair_pair]
    · rw [weight_function_sieve_bilinear_intersection_axioms, Nat.unpair_pair]
      exact b i (by omega)
theorem up {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {v : ∀ a, ι a} (h : flatness_data Γ v) : flatness_data (Γ.index_reindexing_map κ) fun z => v z.1 :=
  h.elim fun f h => ⟨fun e => f e.unpair.1, h.1.comp primrec_fst_unpair, fun z => (h.2 z.1).trans (congrArg (fun p : ℕ × ℕ => f p.1) (Nat.unpair_pair _ _).symm)⟩
theorem main_computable_bound_theorem (L : godel_structure) (K : full_closure_structure) (bounded_minimization_computable_bounded_minimization : bounded_minimization_computable_godel_encoding_and_encodability) (Q : (ℕ → ℕ) → (ℕ → ℂ) → ℕ → ℕ → Prop)
    (predicate_pullback_morphism : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (v : Γ.α → ℕ → ℕ) k E, (∀ i, prime_ideal_with_homogeneous_conditions Γ (v · i)) → prime_ideal_with_homogeneous_conditions Γ k → prime_ideal_with_homogeneous_conditions Γ E → formula_in_context Γ fun a => Q (v a) (Γ.arr a) (k a) (E a)) (co : ∀ v t, ∃ k, ∀ E, Q v t k E)
    {E : ℕ → ℕ → ℕ} (hE : Computable₂ E) (n : ℕ) : ∃ G, Computable G ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ v' : ℕ → ℕ, (∀ i < n, v' i = v i) ∧ ∀ t, ∃ k ≤ G σ, Q v' t k (E (v' 0) k) := by
  obtain ⟨R, growth_bound_extraction, hR⟩ := fold_list hE
  obtain ⟨B, pB, hB⟩ := arith_term_encode n
  have real_combined_power_bound := fun u v a b => (K.num.1 (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) u v a b).1
  have c : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.1.1.1 := up (up (K.num.2.2.2.1 (top L)))
  have m : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.2 := (K.mor ((top L).index_reindexing_map fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have p : Primrec₂ fun c m : ℕ => R m.unpair.1 ((weight_function_sieve_bilinear_intersection_axioms 0 c).pair m.unpair.2) := growth_bound_extraction.comp (primrec_fst_unpair.comp .snd) (Primrec₂.natPair.comp ((primrec_iterate_unpair_snd 0).comp .fst) (primrec_snd_unpair.comp .snd))
  have r := real_combined_power_bound _ _ c m _ p
  have f := predicate_pullback_morphism (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) (fun w i => weight_function_sieve_bilinear_intersection_axioms i w.1.1.1) _ _ (fun i => real_combined_power_bound _ _ c c (fun x _ => weight_function_sieve_bilinear_intersection_axioms i x) ((primrec_iterate_unpair_snd i).comp .fst)) (real_combined_power_bound _ _ m m (fun x _ => x.unpair.2) (primrec_snd_unpair.comp .fst))
    (real_combined_power_bound _ _ r r (fun x _ => x - 1) (Primrec.nat_sub.comp .fst (.const 1)))
  have z := (K.measurable_instance.1 _ _ (fun _ => True) (K.measurable_instance.2.1 _ _ ((K.num.1 _ _ _ r (real_combined_power_bound _ _ r r (fun _ _ => 0) (.const 0))).2.2.2 _ Primrec.eq))).1
  have g := (K.bdd ((top L).index_reindexing_map fun _ => ℕ) (fun _ => Unit) (K.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z m => R m.unpair.1 ((weight_function_sieve_bilinear_intersection_axioms 0 z.1.1).pair m.unpair.2) ≠ 0 ∧ Q (weight_function_sieve_bilinear_intersection_axioms · z.1.1) z.1.2 m.unpair.2 (R m.unpair.1 ((weight_function_sieve_bilinear_intersection_axioms 0 z.1.1).pair m.unpair.2) - 1)) ((K.measurable_instance.1 _ _ _ z).2 f)
  obtain ⟨G, cG, h⟩ := bounded_minimization_computable_bounded_minimization L (fun a M => ∃ m ≤ M, R m.unpair.1 ((weight_function_sieve_bilinear_intersection_axioms 0 a.1).pair m.unpair.2) ≠ 0 ∧ Q (weight_function_sieve_bilinear_intersection_axioms · a.1) a.2 m.unpair.2 (R m.unpair.1 ((weight_function_sieve_bilinear_intersection_axioms 0 a.1).pair m.unpair.2) - 1)) B pB g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      obtain ⟨k, q⟩ := co (weight_function_sieve_bilinear_intersection_axioms · a.1) a.2
      obtain ⟨j, w⟩ := (hR (weight_function_sieve_bilinear_intersection_axioms 0 a.1) k).2
      exact ⟨_, j.pair k, le_rfl, by rw [Nat.unpair_pair]; exact ⟨w, q _⟩⟩⟩
  refine ⟨G, cG, fun σ v l => ?_⟩
  obtain ⟨x, a, b⟩ := hB σ v l
  refine ⟨(weight_function_sieve_bilinear_intersection_axioms · x), b, fun t => ?_⟩
  obtain ⟨j, l, w, q⟩ := h σ (x, t) a
  rw [(hR _ _).1 _ w] at q
  exact ⟨_, j.unpair_right_le.trans l, q⟩
abbrev I (σ s N T : ℕ) := (Fin (s + 1) × (Fin σ → Option (Fin N))) ⊕ Fin T ⊕ Fin N × Fin N
def decode_index (σ s N T : ℕ) (t : ℕ → ℂ) (i : I σ s N T) : ℂ := t (has_injective_code.cd i)
theorem alg_hom_surjective_lift (K : full_closure_structure) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (σ s N T : Γ.α → ℕ) (hσ : prime_ideal_with_homogeneous_conditions Γ σ) (hN : prime_ideal_with_homogeneous_conditions Γ N) :
    (transcendence_period_bounds (Γ.index_reindexing_map fun a => Fin (s a + 1)) fun z => mv_poly_from_option_function fun w => decode_index (σ z.1) (s z.1) (N z.1) (T z.1) (Γ.arr z.1) (.inl (z.2, w))) ∧
      (vec_2 Γ fun a i => decode_index (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inl i))) ∧ vec_2 Γ fun a u => decode_index (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inr u)) := by
  have l : ∀ {Δ : low_rank_decomposition_circuit_complexity_encoding_3} {ι : Δ.α → Type} [∀ a, has_injective_code (ι a)] {v : ∀ a, ι a}, flatness_data Δ v → ∀ (κ : Δ.α → Type) [∀ a, has_injective_code (κ a)],
      (flatness_data Δ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ flatness_data Δ fun a => (.inr (v a) : κ a ⊕ ι a) :=
    fun h κ _ => have q := ((K.bprime_vanishes_on_shifted_rep _ _ κ 0).2.2.2.2.2.2.1 _ h).2; ⟨q.1, q.2.1⟩
  have p : ∀ {Δ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Δ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {v : ∀ a, ι a} {w : ∀ a, κ a}, flatness_data Δ w → flatness_data Δ v → flatness_data Δ fun a => (v a, w a) :=
    fun h h' => ((K.bprime_vanishes_on_shifted_rep _ _ _ 0).2.2.2.2.1 _).2 ⟨h', h⟩
  have t : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Δ.α → Type) [∀ a, has_injective_code (ι a)] (v : ∀ a, ι a), flatness_data Δ v → bounded_degree_condition_witness_weighted_valuation Δ fun a => Δ.arr a (has_injective_code.cd (v a)) := fun Δ ι _ v h => K.morphism_encodability_closure.2.2.1 Δ (fun a => has_injective_code.cd (v a)) h
  refine ⟨((K.map_aeval_2 (Γ.index_reindexing_map fun a => Fin (s a + 1)) (fun z => Fin (N z.1)) ((K.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) _).2.1 (up hN))).1 (fun z => σ z.1) (up hσ)).2.1 _ ?_, ?_, ?_⟩
  · have a := (K.mor (Γ.index_reindexing_map fun a => Fin (s a + 1)) fun z => Fin (σ z.1) → Option (Fin (N z.1))).2.2.2.1
    have b := p a (up (K.mor Γ fun a => Fin (s a + 1)).2.2.2.1)
    exact (t _ _ _ (l b fun w => Fin (T w.1.1) ⊕ Fin (N w.1.1) × Fin (N w.1.1)).1 :)
  · have a := (l (K.mor Γ fun a => Fin (T a)).2.2.2.1 fun w => Fin (N w.1) × Fin (N w.1)).1
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
  · have a := (l (K.mor Γ fun a => Fin (N a) × Fin (N a)).2.2.2.1 fun w => Fin (T w.1)).2
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
theorem mvpoly_eq_sum_monomials_from_support (L : godel_structure) (K : full_closure_structure) {σ s N T : ℕ} (G : Fin (s + 1) → MvPolynomial (Fin N) ℂ) (h : ∀ j, (G j).totalDegree ≤ σ) (y : Fin T → ℂ) (g : Fin N → Fin N → ℂ) :
    ∃ t, G = (fun j => mv_poly_from_option_function fun w => decode_index σ s N T t (.inl (j, w))) ∧ y = (fun i => decode_index σ s N T t (.inr (.inl i))) ∧ g = fun i j => decode_index σ s N T t (.inr (.inr (i, j))) := by
  have n : ∀ c : ℕ, prime_ideal_with_homogeneous_conditions (top L) fun _ => c := fun c => ⟨_, .const c, fun _ => rfl⟩
  choose c e using fun j => (((K.map_aeval_2 (top L) (fun _ => Fin N) ((K.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) _).2.1 (n N))).1 _ (n σ)).1 (0, 0) (G j)).1 (h j)
  have q : ∀ x : I σ s N T → ℂ, decode_index σ s N T (Function.extend has_injective_code.cd x 0) = x := fun x => funext fun i => has_injective_code.inj.extend_apply x 0 i
  refine ⟨Function.extend has_injective_code.cd (Sum.elim (fun p => c p.1 p.2) (Sum.elim y fun u => g u.1 u.2) : I σ s N T → ℂ) 0, ?_⟩
  rw [q]
  exact ⟨funext e, rfl, rfl⟩
end ideal_saturation_main_theorems.E.primitive_recursive_encoding_bounds
