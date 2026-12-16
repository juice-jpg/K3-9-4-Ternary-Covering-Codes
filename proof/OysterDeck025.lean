import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck025OKc3600 : Span terminate 3600 3624:=spanProof terminate 3600 24 (by decide +kernel)
theorem OysterDeck025OKc3624 : Span terminate 3624 3648:=spanProof terminate 3624 24 (by decide +kernel)
theorem OysterDeck025OKc3648 : Span terminate 3648 3672:=spanProof terminate 3648 24 (by decide +kernel)
theorem OysterDeck025OKc3672 : Span terminate 3672 3696:=spanProof terminate 3672 24 (by decide +kernel)
theorem OysterDeck025OKc3696 : Span terminate 3696 3720:=spanProof terminate 3696 24 (by decide +kernel)
theorem OysterDeck025OKc3720 : Span terminate 3720 3744:=spanProof terminate 3720 24 (by decide +kernel)
theorem OysterDeck025OK : Span terminate 3600 3744:=(spanJoin (spanJoin OysterDeck025OKc3600 (spanJoin OysterDeck025OKc3624 OysterDeck025OKc3648)) (spanJoin OysterDeck025OKc3672 (spanJoin OysterDeck025OKc3696 OysterDeck025OKc3720)))
end K3.Oyster
