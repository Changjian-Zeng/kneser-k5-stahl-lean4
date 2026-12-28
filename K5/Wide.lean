import K5.DeepGrid0
import K5.DeepGrid1
import K5.DeepGrid2
import K5.DeepGrid3
import K5.DeepGrid4
import K5.DeepGrid5
import K5.DeepGrid6
import K5.DeepGrid7
import K5.Ranks
namespace K5.Shadow

theorem deep_grid {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 60) : DeepRow n := by
  interval_cases n
  · exact deep13
  · exact deep14
  · exact deep15
  · exact deep16
  · exact deep17
  · exact deep18
  · exact deep19
  · exact deep20
  · exact deep21
  · exact deep22
  · exact deep23
  · exact deep24
  · exact deep25
  · exact deep26
  · exact deep27
  · exact deep28
  · exact deep29
  · exact deep30
  · exact deep31
  · exact deep32
  · exact deep33
  · exact deep34
  · exact deep35
  · exact deep36
  · exact deep37
  · exact deep38
  · exact deep39
  · exact deep40
  · exact deep41
  · exact deep42
  · exact deep43
  · exact deep44
  · exact deep45
  · exact deep46
  · exact deep47
  · exact deep48
  · exact deep49
  · exact deep50
  · exact deep51
  · exact deep52
  · exact deep53
  · exact deep54
  · exact deep55
  · exact deep56
  · exact deep57
  · exact deep58
  · exact deep59
  · exact deep60

theorem wide_cross {n : ℕ} (hn : 11 ≤ n) (hu : n ≤ 60) : CrossRow n := by
  by_cases h : n ≤ 31
  · exact cross_grid hn h
  have h32 : 32 ≤ n := by omega
  interval_cases n
  · exact more_cross32
  · exact more_cross33
  · exact more_cross34
  · exact more_cross35
  · exact more_cross36
  · exact more_cross37
  · exact more_cross38
  · exact more_cross39
  · exact more_cross40
  · exact more_cross41
  · exact more_cross42
  · exact more_cross43
  · exact more_cross44
  · exact more_cross45
  · exact more_cross46
  · exact more_cross47
  · exact more_cross48
  · exact more_cross49
  · exact more_cross50
  · exact more_cross51
  · exact more_cross52
  · exact more_cross53
  · exact more_cross54
  · exact more_cross55
  · exact more_cross56
  · exact more_cross57
  · exact more_cross58
  · exact more_cross59
  · exact more_cross60

end K5.Shadow
