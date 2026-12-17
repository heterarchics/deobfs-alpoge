import Proofs.primitive_recursive_basics
import Proofs.ae_predicate_closure
import Proofs.primitive_recursive_encoding

set_option autoImplicit false
namespace arithmetical_definability.list_encoding_and_primrec_closure
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code

theorem encode_list_upper_bound (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ list_encoding_and_primrec_closure.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, list_encoding_and_primrec_closure.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pair_strict_mono (h x List.mem_cons_self) (encode_list_upper_bound b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem ex_upper_bound_probabilistic_independence_bounds_2 {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {N : Γ.α → ℕ} (hN : prime_ideal_with_homogeneous_conditions Γ N) (P : Γ.α → ℕ → Prop) (h : formula_in_context (Γ.index_reindexing_map fun _ => ℕ) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.word_map_in_power _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem bounded_on : arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_search_properties := by
  intro Γ ι _ _ T N hN
  refine ⟨ex_upper_bound_probabilistic_independence_bounds_2 hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have primrec_snd_unpair : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have pair_unpair_id : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have h_unpair_pair : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, primrec_snd_unpair]
  have T' : adic_completion_fundamentals (Γ.index_reindexing_map fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp primrec_unpair_fst_list_encoding_and_primrec_closure, hm.comp (primrec_unpair_fst_list_encoding_and_primrec_closure.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : flatness_data ((Γ.index_reindexing_map fun _ => ℕ).index_reindexing_map fun z => ι z.1) fun w => eval_composed_with_w_is_zero w.1.2 w.2 := ⟨_, primrec_encode_int_list_default (primrec_unpair_snd_list_encoding_and_primrec_closure.comp primrec_unpair_fst_list_encoding_and_primrec_closure) primrec_unpair_snd_list_encoding_and_primrec_closure, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (h_unpair_pair _ _ _) (primrec_snd_unpair _ _).symm⟩
  have real_combined_power_bound : prime_ideal_with_homogeneous_conditions ((Γ.index_reindexing_map fun _ => ℕ).index_reindexing_map fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (primrec_unpair_fst_list_encoding_and_primrec_closure.comp primrec_unpair_fst_list_encoding_and_primrec_closure), fun w => (e _).trans (congrArg g (pair_unpair_id _ _ _))⟩
  have degree_triple := primrec_rel_composition (natAbs_preserves_primrec n1) real_combined_power_bound (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := bounded_quantifier_primrec_rel T' (fun z i => (eval_composed_with_w_is_zero z.2 i).natAbs ≤ N z.1) degree_triple
  refine almost_everywhere_congruent_iff (ex_upper_bound_probabilistic_independence_bounds_2 (N := fun a => list_encoding_and_primrec_closure.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, top_is_primrec.comp (primrec_double_plus_one_list_encoding_and_primrec_closure hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (eval_composed_with_w_is_zero A i).natAbs ≤ N a) ∧ P a (eval_composed_with_w_is_zero A)) (ae_conjunction ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : eval_composed_with_w_is_zero (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [eval_composed_with_w_is_zero, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (encode_list_upper_bound (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [natAbs_eq_cd_div_two] at this
  omega
end arithmetical_definability.list_encoding_and_primrec_closure
