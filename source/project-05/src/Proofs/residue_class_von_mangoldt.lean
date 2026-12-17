module
public import Proofs.squarefree_sieve_density
import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3

namespace residue_class_von_mangoldt

open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem residue_class_sum_von_mangoldt (q : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, a < q) (n : ℕ) :
    ∑ a ∈ S, residueClass (a : ZMod q) n = if n % q ∈ S then vonMangoldt n else 0 := by
  have key : ∀ a ∈ S, residueClass (a : ZMod q) n = if n % q = a then vonMangoldt n else 0 := by
    intro a ha
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (hS a ha)]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]

end residue_class_von_mangoldt

open ArithmeticFunction ArithmeticFunction.vonMangoldt residue_class_von_mangoldt in
theorem restates_residue_class_sum : residue_class_von_mangoldt := by
  intro q S hq hS
  have : NeZero q := ⟨by omega⟩
  have hex : ∀ a ∈ S, ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, residueClass (a : ZMod q) n / (n : ℝ) ^ x :=
    fun a ha => LSeries_residueClass_lower_bound ((ZMod.isUnit_iff_coprime a q).mpr (hS a ha).2)
  choose! galois_orbit_finiteness_2 hCf using hex
  refine ⟨∑ a ∈ S, galois_orbit_finiteness_2 a, fun x hx1 hx2 => ?_⟩
  have hsum : ∀ a ∈ S, Summable fun n : ℕ => residueClass (a : ZMod q) n / (n : ℝ) ^ x := fun a _ =>
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one _).trans_lt <| mod_cast hx1
  have existence_special_eigenvector : ∀ n : ℕ, ∑ a ∈ S, residueClass (a : ZMod q) n / (n : ℝ) ^ x =
      (if n % q ∈ S then vonMangoldt n else 0) / (n : ℝ) ^ x := fun n => by
    rw [← Finset.sum_div, residue_class_sum_von_mangoldt q S (fun a ha => (hS a ha).1) n]
  have ideal_restriction_norm_bound : ∑ a ∈ S, ((q.totient : ℝ)⁻¹ / (x - 1) - galois_orbit_finiteness_2 a) ≤
      ∑ a ∈ S, ∑' n, residueClass (a : ZMod q) n / (n : ℝ) ^ x :=
    Finset.sum_le_sum fun a ha => hCf a ha ⟨hx1, hx2⟩
  rw [← Summable.tsum_finsetSum hsum] at ideal_restriction_norm_bound
  simp only [existence_special_eigenvector, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ideal_restriction_norm_bound
  calc ((S.card : ℝ) / q.totient) / (x - 1) - ∑ a ∈ S, galois_orbit_finiteness_2 a
      = (S.card : ℝ) * ((q.totient : ℝ)⁻¹ / (x - 1)) - ∑ a ∈ S, galois_orbit_finiteness_2 a := by ring
    _ ≤ _ := ideal_restriction_norm_bound

end bounded_height_framework.squarefree_value_density_3
