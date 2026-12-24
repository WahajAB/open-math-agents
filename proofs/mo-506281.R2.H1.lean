import OMAReductions.R_mo_506281_R2

/-!
# Both directions of the terminal-prime count test

Credit: @WahajAB. The endpoints incorporate both strict upper bounds on
the excess and exclude every prime already dividing the core.
-/

open Finset

private theorem rise (m L U : ℕ) :
    let c := fun t : ℕ => ((range (t+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)).card
    c L < c U ↔ ∃ r : ℕ, r.Prime ∧ ¬r ∣ m ∧ L < r ∧ r ≤ U := by
  let F := fun t : ℕ => (range (t+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)
  have mem (r t : ℕ) : r ∈ F t ↔ r ≤ t ∧ r.Prime ∧ ¬r ∣ m := by
    simp only [F, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · intro h
    obtain ⟨r, hu, hl⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨ru, hr, hn⟩ := (mem r U).mp hu
    exact ⟨r, hr, hn, lt_of_not_ge (fun e => hl ((mem r L).mpr ⟨e,hr,hn⟩)), ru⟩
  · rintro ⟨r, hr, hn, hl, hu⟩
    apply card_lt_card (s := F L) (t := F U)
    constructor
    · intro i hi
      obtain ⟨il, hip⟩ := (mem i L).mp hi
      exact (mem i U).mpr ⟨by omega, hip⟩
    · intro sub
      exact hl.not_ge ((mem r L).mp (sub ((mem r U).mpr ⟨hu,hr,hn⟩))).1

theorem OMA.solution : OMA.R_mo_506281_R2.H1 := by
  intro m w hw s B D c hs
  have hd : 0 < D := Nat.sub_pos_of_lt hs
  have eq (r : ℕ) (hr : r.Prime) (hn : ¬r ∣ m) :
      (∑ i ∈ (m*r).divisors, i) + r*D = 2*(m*r) + s := by
    rw [(hr.coprime_iff_not_dvd.mpr hn).symm.sum_divisors_mul, hr.divisors,
      sum_insert (by simpa only [mem_singleton] using hr.one_lt.ne), sum_singleton]
    change s*(1+r)+r*D = _
    have e : s + D = 2*m := Nat.add_sub_of_le hs.le
    calc
      _ = r*(s+D) + s := by ring
      _ = _ := by rw [e]; ring
  refine (rise m (max ((s-w)/D) (s/(D+1))) ((s-B-1)/D)).trans ?_
  constructor
  · rintro ⟨r, hr, hn, hl, hu⟩
    obtain ⟨a, b⟩ := max_lt_iff.mp hl
    rw [Nat.div_lt_iff_lt_mul hd] at a
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.mul_succ] at b
    rw [Nat.le_div_iff_mul_le hd] at hu
    have pos := Nat.mul_pos hr.pos hd
    have e := eq r hr hn
    exact ⟨r, s-r*D, hr, hn, by omega, by omega, lt_min (by omega) (by omega)⟩
  · rintro ⟨r, h, hr, hn, he, hb, ht⟩
    have e := eq r hr hn
    have pos := Nat.mul_pos hr.pos hd
    obtain ⟨hw', hr'⟩ := lt_min_iff.mp ht
    refine ⟨r, hr, hn, max_lt ?_ ?_, (Nat.le_div_iff_mul_le hd).mpr (by omega)⟩
    · rw [Nat.div_lt_iff_lt_mul hd]
      omega
    · rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.mul_succ]
      omega
